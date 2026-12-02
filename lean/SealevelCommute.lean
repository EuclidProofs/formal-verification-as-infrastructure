/-
  Euclid Research — mechanised results for
  "Formal Verification as Infrastructure" (Technical Report, Dec 2026)

  Theorem 3.4  Inductive invariant principle
  Theorem 3.6  Commutation of non-conflicting (frame-disjoint) transactions
  Corollary    Swapping adjacent non-conflicting transactions in a schedule
               does not change the final state
  Runtime      Any program run by the runtime is a framed transaction (F1, F2),
               so declared-lock-disjoint transactions commute for any programs

  Core Lean 4 only (no Mathlib). Check with:  lean SealevelCommute.lean
-/

namespace Euclid.Sealevel

/-! ## Theorem 3.4 — inductive invariants -/

inductive Reachable {S I E : Type} (step : S → I → Except E S) (s0 : S) : S → Prop
  | init : Reachable step s0 s0
  | next {s s' : S} {i : I} :
      Reachable step s0 s → step s i = .ok s' → Reachable step s0 s'

theorem invariant_of_inductive {S I E : Type} {step : S → I → Except E S} {s0 : S}
    (Inv : S → Prop)
    (h0 : Inv s0)
    (hstep : ∀ s i s', Inv s → step s i = .ok s' → Inv s') :
    ∀ s, Reachable step s0 s → Inv s := by
  intro s hr
  induction hr with
  | init => exact h0
  | @next s s' i _ hs ih => exact hstep s i s' ih hs

/-! ## Theorem 3.6 — commutation of non-conflicting transactions -/

/-- A state assigns an account to every key. -/
abbrev State (Key Account : Type) := Key → Account

/-- A framed transaction (Definition 3.5). Read/write sets are predicates on keys;
    failure is any outcome confined to `writes` (e.g., a fee charged to a
    writable fee payer), so `run` is total. -/
structure Tx (Key Account : Type) where
  reads    : Key → Prop
  writes   : Key → Prop
  run      : State Key Account → State Key Account
  /-- (F1) Frame: keys outside the write set are untouched. -/
  frame    : ∀ σ k, ¬ writes k → run σ k = σ k
  /-- (F2) Locality: the written values depend only on the declared footprint. -/
  locality : ∀ σ τ, (∀ k, reads k ∨ writes k → σ k = τ k) →
               ∀ k, writes k → run σ k = run τ k

variable {Key Account : Type}

/-- Declared footprint: read set ∪ write set. -/
def Tx.touches (t : Tx Key Account) (k : Key) : Prop := t.reads k ∨ t.writes k

/-- Neither transaction writes anything the other one touches. -/
def NoConflict (t₁ t₂ : Tx Key Account) : Prop :=
  (∀ k, t₁.writes k → ¬ t₂.touches k) ∧ (∀ k, t₂.writes k → ¬ t₁.touches k)

theorem NoConflict.symm {t₁ t₂ : Tx Key Account} (h : NoConflict t₁ t₂) :
    NoConflict t₂ t₁ := ⟨h.2, h.1⟩

/-- **Theorem 3.6.** Non-conflicting transactions commute. -/
theorem commute (t₁ t₂ : Tx Key Account) (h : NoConflict t₁ t₂) :
    t₂.run ∘ t₁.run = t₁.run ∘ t₂.run := by
  obtain ⟨h₁, h₂⟩ := h
  funext σ k
  show t₂.run (t₁.run σ) k = t₁.run (t₂.run σ) k
  -- Running t₂ leaves t₁'s footprint unchanged, and vice versa.
  have agree₁ : ∀ j, t₁.reads j ∨ t₁.writes j → σ j = t₂.run σ j := fun j hj =>
    (t₂.frame σ j (fun hw => h₂ j hw hj)).symm
  have agree₂ : ∀ j, t₂.reads j ∨ t₂.writes j → σ j = t₁.run σ j := fun j hj =>
    (t₁.frame σ j (fun hw => h₁ j hw hj)).symm
  by_cases hw₁ : t₁.writes k
  · -- k is written by t₁, so not by t₂
    have hn₂ : ¬ t₂.writes k := fun hw₂ => h₁ k hw₁ (Or.inr hw₂)
    rw [t₂.frame (t₁.run σ) k hn₂]
    exact t₁.locality σ (t₂.run σ) agree₁ k hw₁
  · by_cases hw₂ : t₂.writes k
    · -- k is written by t₂ only
      rw [t₁.frame (t₂.run σ) k hw₁]
      exact (t₂.locality σ (t₁.run σ) agree₂ k hw₂).symm
    · -- k is written by neither
      rw [t₂.frame (t₁.run σ) k hw₂, t₁.frame σ k hw₁,
          t₁.frame (t₂.run σ) k hw₁, t₂.frame σ k hw₂]

/-! ## Corollary — serialisability by adjacent swaps -/

/-- Run a schedule left to right. -/
def runAll : List (Tx Key Account) → State Key Account → State Key Account
  | [],      σ => σ
  | t :: ts, σ => runAll ts (t.run σ)

/-- Swapping two adjacent non-conflicting transactions anywhere in a schedule
    leaves the final state unchanged. Repeating this turns any order of pairwise
    non-conflicting transactions into any other. -/
theorem runAll_swap (pre post : List (Tx Key Account)) (t₁ t₂ : Tx Key Account)
    (h : NoConflict t₁ t₂) (σ : State Key Account) :
    runAll (pre ++ t₁ :: t₂ :: post) σ = runAll (pre ++ t₂ :: t₁ :: post) σ := by
  induction pre generalizing σ with
  | nil =>
    show runAll post (t₂.run (t₁.run σ)) = runAll post (t₁.run (t₂.run σ))
    have := congrFun (commute t₁ t₂ h) σ
    exact congrArg (runAll post) this
  | cons t ts ih =>
    exact ih (t.run σ)

end Euclid.Sealevel

/-! # From the abstract frame discipline to the runtime

  F1 and F2 are not obligations on individual programs. They are enforced by the
  runtime for *every* program:
  * a program only receives the accounts the transaction declared (account loading);
  * the runtime may reject the result by any check that looks only at declared
    accounts (read-only unchanged, owner rules, lamport conservation, ...);
  * only declared-writable accounts are committed;
  * the fee is charged to the fee payer, which must be declared writable.
  `Program` is an arbitrary function, so this covers every program, including
  malicious ones and whole instruction sequences with cross-program invocations.
-/

namespace Euclid.Runtime
open Euclid.Sealevel

-- `if_pos`/`if_neg` are deprecated aliases in recent Lean versions; kept for
-- compatibility across toolchains.
set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {Key Account Env : Type} [DecidableEq Key]

/-- The account keys a transaction declares, with their lock modes. -/
structure Msg (Key : Type) where
  loaded   : Key → Bool
  writable : Key → Bool
  payer    : Key
  w_sub    : ∀ k, writable k = true → loaded k = true
  payer_w  : writable payer = true

/-- Runtime parameters: a fee rule (`none` = cannot pay, transaction dropped) and a
    post-execution check that sees only the declared accounts before and after. -/
structure Runtime (Key Account Env : Type) where
  fee   : Env → Account → Option Account
  check : Env → (Key → Option Account) → (Key → Option Account) → Bool

/-- Any program: given the block environment (sysvars) and the declared accounts,
    it fails or proposes a new state. -/
abbrev Program (Key Account Env : Type) :=
  Env → (Key → Option Account) → Except String (State Key Account)

/-- What a program can see: declared accounts only. -/
def view (m : Msg Key) (σ : State Key Account) : Key → Option Account :=
  fun k => if m.loaded k = true then some (σ k) else none

def payFee (m : Msg Key) (a : Account) (σ : State Key Account) : State Key Account :=
  fun k => if k = m.payer then a else σ k

/-- Only declared-writable accounts are committed. -/
def commit (m : Msg Key) (σ out : State Key Account) : State Key Account :=
  fun k => if m.writable k = true then out k else σ k

def finish (R : Runtime Key Account Env) (e : Env) (m : Msg Key) (σ₁ : State Key Account) :
    Except String (State Key Account) → State Key Account
  | .error _ => σ₁
  | .ok out  => if R.check e (view m σ₁) (view m out) then commit m σ₁ out else σ₁

/-- Execute one transaction: charge the fee, run the program on its declared
    accounts, check, and commit writable accounts (fee is kept on failure). -/
def exec (R : Runtime Key Account Env) (P : Program Key Account Env) (e : Env)
    (m : Msg Key) (σ : State Key Account) : State Key Account :=
  match R.fee e (σ m.payer) with
  | none   => σ
  | some a => finish R e m (payFee m a σ) (P e (view m (payFee m a σ)))

theorem exec_none {R : Runtime Key Account Env} {P : Program Key Account Env} {e : Env}
    {m : Msg Key} {σ : State Key Account} (h : R.fee e (σ m.payer) = none) :
    exec R P e m σ = σ := by
  unfold exec; rw [h] <;> rfl

theorem exec_some {R : Runtime Key Account Env} {P : Program Key Account Env} {e : Env}
    {m : Msg Key} {σ : State Key Account} {a : Account} (h : R.fee e (σ m.payer) = some a) :
    exec R P e m σ = finish R e m (payFee m a σ) (P e (view m (payFee m a σ))) := by
  unfold exec; rw [h] <;> rfl

/-! ## F1: frame -/

theorem payFee_frame (m : Msg Key) (a : Account) (σ : State Key Account) (k : Key)
    (hk : ¬ m.writable k = true) : payFee m a σ k = σ k := by
  have hne : k ≠ m.payer := fun h => hk (by rw [h]; exact m.payer_w)
  show (if k = m.payer then a else σ k) = σ k
  rw [if_neg hne]

theorem commit_frame (m : Msg Key) (σ out : State Key Account) (k : Key)
    (hk : ¬ m.writable k = true) : commit m σ out k = σ k := by
  show (if m.writable k = true then out k else σ k) = σ k
  rw [if_neg hk]

theorem finish_frame (R : Runtime Key Account Env) (e : Env) (m : Msg Key)
    (σ₁ : State Key Account) (k : Key) (hk : ¬ m.writable k = true) :
    ∀ r, finish R e m σ₁ r k = σ₁ k
  | .error _ => rfl
  | .ok out => by
    show (if R.check e (view m σ₁) (view m out) = true then commit m σ₁ out else σ₁) k = σ₁ k
    by_cases hc : R.check e (view m σ₁) (view m out) = true
    · rw [if_pos hc]; exact commit_frame m σ₁ out k hk
    · rw [if_neg hc]

theorem exec_frame (R : Runtime Key Account Env) (P : Program Key Account Env) (e : Env)
    (m : Msg Key) (σ : State Key Account) (k : Key) (hk : ¬ m.writable k = true) :
    exec R P e m σ k = σ k := by
  cases hf : R.fee e (σ m.payer) with
  | none => rw [exec_none hf]
  | some a =>
    rw [exec_some hf, finish_frame R e m _ k hk]
    exact payFee_frame m a σ k hk

/-! ## F2: locality -/

theorem view_congr (m : Msg Key) {σ τ : State Key Account}
    (h : ∀ j, m.loaded j = true → σ j = τ j) : view m σ = view m τ := by
  funext j
  show (if m.loaded j = true then some (σ j) else none)
     = (if m.loaded j = true then some (τ j) else none)
  by_cases hj : m.loaded j = true
  · rw [if_pos hj, if_pos hj, h j hj]
  · rw [if_neg hj, if_neg hj]

theorem payFee_agree (m : Msg Key) (a : Account) {σ τ : State Key Account}
    (h : ∀ j, m.loaded j = true → σ j = τ j) :
    ∀ j, m.loaded j = true → payFee m a σ j = payFee m a τ j := by
  intro j hj
  show (if j = m.payer then a else σ j) = (if j = m.payer then a else τ j)
  by_cases hp : j = m.payer
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp, h j hj]

theorem finish_local (R : Runtime Key Account Env) (e : Env) (m : Msg Key)
    {σ₁ τ₁ : State Key Account} (h1 : ∀ j, m.loaded j = true → σ₁ j = τ₁ j)
    {k : Key} (hk : m.writable k = true) :
    ∀ r, finish R e m σ₁ r k = finish R e m τ₁ r k
  | .error _ => h1 k (m.w_sub k hk)
  | .ok out => by
    show (if R.check e (view m σ₁) (view m out) = true then commit m σ₁ out else σ₁) k
       = (if R.check e (view m τ₁) (view m out) = true then commit m τ₁ out else τ₁) k
    rw [view_congr m h1]
    by_cases hc : R.check e (view m τ₁) (view m out) = true
    · rw [if_pos hc, if_pos hc]
      show (if m.writable k = true then out k else σ₁ k)
         = (if m.writable k = true then out k else τ₁ k)
      rw [if_pos hk, if_pos hk]
    · rw [if_neg hc, if_neg hc]
      exact h1 k (m.w_sub k hk)

theorem exec_local (R : Runtime Key Account Env) (P : Program Key Account Env) (e : Env)
    (m : Msg Key) (σ τ : State Key Account)
    (hag : ∀ j, m.loaded j = true → σ j = τ j) (k : Key) (hk : m.writable k = true) :
    exec R P e m σ k = exec R P e m τ k := by
  have hpay : σ m.payer = τ m.payer := hag _ (m.w_sub _ m.payer_w)
  cases hf : R.fee e (τ m.payer) with
  | none =>
    have hf' : R.fee e (σ m.payer) = none := by rw [hpay]; exact hf
    rw [exec_none hf', exec_none hf]
    exact hag k (m.w_sub k hk)
  | some a =>
    have hf' : R.fee e (σ m.payer) = some a := by rw [hpay]; exact hf
    have h1 := payFee_agree m a hag
    rw [exec_some hf', exec_some hf, view_congr m h1]
    exact finish_local R e m h1 hk _

/-! ## Every program, run by the runtime, is a framed transaction -/

theorem loaded_touch (m : Msg Key) (j : Key) (hj : m.loaded j = true) :
    (m.loaded j = true ∧ ¬ m.writable j = true) ∨ m.writable j = true := by
  by_cases hw : m.writable j = true
  · exact Or.inr hw
  · exact Or.inl ⟨hj, hw⟩

/-- **Runtime framing.** Read set = declared read-only accounts, write set = declared
    writable accounts; F1 and F2 are discharged for an arbitrary program `P`. -/
def toTx (R : Runtime Key Account Env) (P : Program Key Account Env) (e : Env)
    (m : Msg Key) : Tx Key Account where
  reads k  := m.loaded k = true ∧ ¬ m.writable k = true
  writes k := m.writable k = true
  run      := exec R P e m
  frame    := fun σ k hk => exec_frame R P e m σ k hk
  locality := fun σ τ h k hk =>
    exec_local R P e m σ τ (fun j hj => h j (loaded_touch m j hj)) k hk

theorem not_touch {R : Runtime Key Account Env} {P : Program Key Account Env} {e : Env}
    (m : Msg Key) (k : Key) (hl : m.loaded k = false) : ¬ (toTx R P e m).touches k := by
  intro ht
  change (m.loaded k = true ∧ ¬ m.writable k = true) ∨ m.writable k = true at ht
  rcases ht with ⟨hr, _⟩ | hw
  · exact absurd (hr.symm.trans hl) (by decide)
  · exact absurd ((m.w_sub k hw).symm.trans hl) (by decide)

/-- **Sealevel lock rule.** If neither transaction write-locks an account the other
    declares, the two commute, for any programs whatsoever. -/
theorem exec_commute (R : Runtime Key Account Env) (P₁ P₂ : Program Key Account Env)
    (e : Env) (m₁ m₂ : Msg Key)
    (h₁ : ∀ k, m₁.writable k = true → m₂.loaded k = false)
    (h₂ : ∀ k, m₂.writable k = true → m₁.loaded k = false) :
    exec R P₂ e m₂ ∘ exec R P₁ e m₁ = exec R P₁ e m₁ ∘ exec R P₂ e m₂ :=
  commute (toTx R P₁ e m₁) (toTx R P₂ e m₂)
    ⟨fun k hw ht => not_touch m₂ k (h₁ k hw) ht,
     fun k hw ht => not_touch m₁ k (h₂ k hw) ht⟩

end Euclid.Runtime

-- Expected: only standard axioms (propext, Classical.choice, Quot.sound), no sorryAx.
#print axioms Euclid.Sealevel.invariant_of_inductive
#print axioms Euclid.Sealevel.commute
#print axioms Euclid.Sealevel.runAll_swap
#print axioms Euclid.Runtime.toTx
#print axioms Euclid.Runtime.exec_commute
