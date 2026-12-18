# Exact Extended Clifford Stabilizers, Orbit Cardinalities, and Circularly Symmetric Classification of MUB-Balanced States in Odd Prime Power Dimensions

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and four-layer machine verification suite resolving:
1. **Theorem 1:** The Extended Clifford Stabilizer and Orbit-Cardinality Conjecture of Appleby, Bengtsson, and Dang (*Quantum Inf. Comput.* **15**, 1261-1294, 2015, Section 11) for all odd prime powers $d = p^n \equiv 3 \pmod 4$, including the sharp exception at $d = 3$ ($|\mathrm{Stab}_{\mathrm{PEC}(3)}(\rho_0)| = 48$, orbit size $9$).
2. **Theorem 2:** Non-existence of circularly symmetric ($SO(2,\mathbb{F}_d)$-invariant) minimum uncertainty states (MUS) and MUB-balanced states across all odd prime powers $d = p^n \equiv 1 \pmod 4$.
3. **Theorem 3:** Complete Weil-character classification of all $d$ circularly symmetric pure states for $d = p^n \equiv 3 \pmod 4$, uniqueness of $|\psi_0\rangle$ under radial sign reversal ($O^{\pm}(2,\mathbb{F}_d)$-invariance), and strict MUS vs MUB-balanced separation via exact integer witnesses at $d = 23$ (3rd moment) and $d = 71$ (4th moment).
4. **Theorem 4:** Complete unconditional classification of all MUB-balanced pure states in $d = 3$ (unique $9$-element Hesse Clifford orbit).

## Verification Layers

- **Layer 1 (`verify/verify_zero_float.py`):** Exact integer/rational arithmetic (AST `(0,0,0)` zero-float).
- **Layer 2 (`verify/hp_check.py`):** Independent $60$-digit `mpmath` cross-verification.
- **Layer 3 (`tests/test_mub_balanced.py`):** `pytest -W error` suite with AST static audit, Lean hygiene audit, cross-layer JSON consistency, and adversarial negative controls.
- **Layer 4 (`lean/`):** 18 `Init`-only Lean 4.36.0 theorems (`-DwarningAsError=true`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, zero `Classical.choice`, zero `sorry`, zero `native_decide`).
- **TeX Parity (`verify/check_tex_parity.py`):** Parses real values, hashes, and theorem names from `paper/main.tex` against all JSON and Lean artifacts.

## Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
python verify/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean
```
