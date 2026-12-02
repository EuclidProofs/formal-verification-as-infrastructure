# Formal Verification as Infrastructure

**Lean 4, State-Transition Models for High-Throughput Networks, and the Economics of Mathematical Certainty**

*Euclid Research · Technical Report · December 2026*

[![CI](https://github.com/EuclidProofs/formal-verification-as-infrastructure/actions/workflows/ci.yml/badge.svg)](https://github.com/EuclidProofs/formal-verification-as-infrastructure/actions/workflows/ci.yml)
[![Lean 4 Core Only](https://img.shields.io/badge/Lean%204-Core%20Only%20(Zero%20Mathlib)-14213D)](lean/SealevelCommute.lean)
[![Zero Sorry](https://img.shields.io/badge/Axioms-Core%20Only%20%7C%200%20sorry-10b981)](lean/SealevelCommute.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

> **Read the Technical Report:** [**`paper/euclid-fv-infrastructure.pdf`**](paper/euclid-fv-infrastructure.pdf) *(19 pages, compiled with XeTeX/Tectonic; full Lean 4 source reproduced in Appendix A)*

---

## Abstract

Security assurance for decentralised protocols is still dominated by the manual audit: a time-boxed, expert review of a code snapshot that produces a report rather than a guarantee. As high-throughput networks such as Solana move toward sub-second deterministic finality and ever-higher transaction throughput, three quantities grow together: the value held by programs, the rate at which adversaries can probe program state, and the frequency with which program code is upgraded. Each degrades the protective value of a point-in-time review.

This report presents:
1. **Logical & Engineering Foundations of Lean 4 (§2):** Dependent type theory, the *de Bruijn* kernel trust boundary, auditable axioms (`#print axioms`), and Lean 4 as both executable runtime model and proof substrate.
2. **Formal Solana-Style State-Transition & Sealevel Runtime Model (§3, Appendix A):** An inductive-invariant principle, checked transfer conservation, a frame-condition commutation and serialisability proof for non-conflicting transactions, and a proof that the runtime's account-loading and commit discipline discharges the frame conditions `(F1)` and `(F2)` for **every** program—including adversarial code and cross-program invocations—so any two transactions with non-conflicting account locks commute.
3. **Throughput as a Security Parameter & Historical Evidence (§3.5–§4):** An exponential adversarial discovery model, a ten-dimension comparison of manual audits, fuzzing, and machine-checked proof, and an analysis of three historical Solana incidents (Wormhole, Cashio, Mango Markets) alongside an explicit scope boundary of what formal verification does *not* cover.
4. **Security Economics of Proof (§5):** A closed-form expected-loss model proving that the break-even value-at-risk $V^*$ above which formal verification dominates falls monotonically with upgrade frequency $\lambda$ and approaches a floor governed solely by the marginal cost of re-proof $c_m$.

---

## Mechanised Lean 4 Results (`lean/SealevelCommute.lean`)

All results in Section 3 are mechanised in a single, self-contained **pure Lean 4** file ([`lean/SealevelCommute.lean`](lean/SealevelCommute.lean)) with **zero Mathlib dependency**, **zero warnings**, and **zero `sorry`** placeholders.

| Paper Result | Lean 4 Declaration | Kernel `#print axioms` Output |
| :--- | :--- | :--- |
| **Theorem 3.4** (Inductive invariant) | `Euclid.Sealevel.invariant_of_inductive` | *no axioms* |
| **Theorem 3.6** (Commutation of non-conflicting txs) | `Euclid.Sealevel.commute` | `[propext, Classical.choice, Quot.sound]` |
| **Corollary 3.7** (Adjacent-swap serialisability) | `Euclid.Sealevel.runAll_swap` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 3.9** (Runtime framing for arbitrary programs) | `Euclid.Runtime.toTx` | `[Quot.sound]` |
| **Corollary 3.10** (Sealevel lock rule) | `Euclid.Runtime.exec_commute` | `[propext, Classical.choice, Quot.sound]` |

---

## Economic Break-Even Model (§5)

For a protocol holding value-at-risk $V$ and shipping $\lambda$ upgrades per year—with per-change defect-escape rate $q$, specification coverage $\varphi \in [0,1]$, specification-error probability $\varepsilon \in [0,1]$, initial proof cost $c_p$, and marginal re-proof cost $c_m$—verification is economically justified whenever $V > V^*$:

$$V^* = \frac{c_p + \lambda c_m}{\lambda q \varphi (1 - \varepsilon)} = \frac{c_p}{\lambda q \varphi (1 - \varepsilon)} + \frac{c_m}{q \varphi (1 - \varepsilon)}$$

**Illustrative break-even $V^*$ vs upgrade frequency $\lambda$** ($c_p$ = \$150k, $c_m$ = \$5k, $q = 0.02$, $\varphi = 0.50$, $\varepsilon = 0.10$):

| Upgrades / year ($\lambda$) | 1 | 2 | 4 | 6 | 12 | 24 | $\infty$ *(floor)* |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Break-even $V^*$** | \$17.2M | \$8.9M | \$4.7M | \$3.3M | \$1.9M | \$1.3M | **\$0.56M** |

*(Parameters are illustrative assumptions; Section 5.3 reports a full sensitivity grid across $q \in [0.005, 0.04]$ and $\varphi \in [0.25, 0.75]$.)*

---

## Reproducing Proofs & Compiling the Paper

### 1. Independently Re-Check the Lean 4 Kernel Proofs
Requires only Lean 4 (no Mathlib, no external Lake packages):

```bash
lean lean/SealevelCommute.lean
```

Expected output (exit code `0`, zero warnings):
```text
'Euclid.Sealevel.invariant_of_inductive' does not depend on any axioms
'Euclid.Sealevel.commute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Euclid.Sealevel.runAll_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Euclid.Runtime.toTx' depends on axioms: [Quot.sound]
'Euclid.Runtime.exec_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Recompile the Technical Report PDF
Using [Tectonic](https://tectonic-typesetting.github.io/) (recommended, auto-fetches XeTeX packages):

```bash
cd paper
tectonic euclid-fv-infrastructure.tex
```

Or with standard XeLaTeX (run twice to resolve cross-references):

```bash
cd paper
xelatex euclid-fv-infrastructure.tex
xelatex euclid-fv-infrastructure.tex
```

---

## Repository Structure

```text
formal-verification-as-infrastructure/
├── .github/workflows/ci.yml           # Cloud CI: Lean 4 kernel audit + Tectonic PDF build
├── lean/
│   ├── lean-toolchain                 # Pinned Lean 4 toolchain
│   └── SealevelCommute.lean           # Self-contained core Lean 4 mechanisation (Appendix A)
├── paper/
│   ├── euclid-fv-infrastructure.tex   # Full XeLaTeX source (pulls ../lean/SealevelCommute.lean)
│   └── euclid-fv-infrastructure.pdf   # Compiled 19-page technical report
├── LICENSE                            # MIT License
└── README.md
```

---

## Related Work by Euclid Research

- [`EuclidProofs/euclid-optproof`](https://github.com/EuclidProofs/euclid-optproof) — Proof-carrying Solana sBPF bytecode optimiser verified in Lean 4 against `lean-svm`.
- [`EuclidProofs/token-2022-fee-proofs`](https://github.com/EuclidProofs/token-2022-fee-proofs) — Lean 4 proofs of Solana Token-2022 transfer-fee arithmetic.
- [`EuclidProofs/euclid-erdos-835`](https://github.com/EuclidProofs/euclid-erdos-835) & [`EuclidProofs/euclid-erdos-307`](https://github.com/EuclidProofs/euclid-erdos-307) — Pure Lean 4 formalisations and computational frontier studies of open Erdős problems.

---

## Citation

```bibtex
@techreport{euclid2026fvinfrastructure,
  author      = {{Euclid Research}},
  title       = {Formal Verification as Infrastructure: Lean 4, State-Transition Models for High-Throughput Networks, and the Economics of Mathematical Certainty},
  institution = {Euclid Research},
  year        = {2026},
  month       = dec,
  url         = {https://github.com/EuclidProofs/formal-verification-as-infrastructure}
}
```
