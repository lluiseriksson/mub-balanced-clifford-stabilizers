# Exact Restricted Extended Clifford Stabilizers and Circularly Symmetric MUB-Balanced and Minimum-Uncertainty States in Odd Prime Power Dimensions

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and four complementary verification layers for:
1. **Theorem 1:** Resolution of the restricted extended Clifford stabilizer and orbit-cardinality conjecture of Appleby, Bengtsson, and Dang (*Quantum Inf. Comput.* **15**, 1261-1294, 2015, Section 11) in $\mathrm{PEC}_{\mathrm{res}}(d) \cong \mathbb{F}_d^2 \rtimes \mathrm{SL}^{\pm}(2,\mathbb{F}_d)$ for all odd prime powers $d = p^n \equiv 3 \pmod 4$, including the $d = 3$ boundary case ($|\mathrm{Stab}| = 48$, orbit size $9$).
2. **Theorem 2:** Non-existence of circularly symmetric ($\mathrm{SO}(2,\mathbb{F}_d)$-invariant) minimum uncertainty states (MUS) and MUB-balanced states across all odd prime powers $d = p^n \equiv 1 \pmod 4$.
3. **Theorem 3:** Parametrization of all $d$ circularly symmetric pure states for $d = p^n \equiv 3 \pmod 4$ via the $\chi_2$-twisted Weil lift $U_R = \chi_2(R)\mathcal{W}(R)$, uniqueness of $\rho_0$ under radial sign reversal ($O^{\pm}(2,\mathbb{F}_d)$-invariance), and existential MUS vs MUB-balanced separation via exact integer witnesses at $d = 23$ ($g_{23}=R(2)$, 3rd moment) and $d = 71$ ($g_{71}=R(9)$, 4th moment).
4. **Theorem 4:** Independent exact Radon-inversion proof across all $216$ striation assignments of the complete $d = 3$ classification (unique $9$-element Hesse Clifford orbit).

## Verification Layers

- **Layer 1 (`verify/verify_zero_float.py`):** Exact integer/rational arithmetic (AST `(0,0,0)` zero-float).
- **Layer 2 (`verify/hp_check.py`):** Independent $60$-digit `mpmath` numerical cross-checks ($<10^{-50}$ residual).
- **Layer 3 (`tests/test_mub_balanced.py`):** `pytest -W error` suite with AST static audit, Lean hygiene audit, cross-layer JSON consistency, and adversarial negative controls.
- **Layer 4 (`lean/`):** 18 `Init`-only Lean 4.36.0 theorems (`-DwarningAsError=true`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, zero `Classical.choice`, zero `sorry`, zero `native_decide`) formalizing 9 universally quantified algebraic inequalities/identities, 3 fixed-dimension integer certificates, and 6 pure-kernel finite-field certificates.
- **TeX Parity (`verify/check_tex_parity.py`):** Checks numerical values, SHA-256 digests, generator conventions, prose hygiene, and Lean theorem table parity in `paper/main.tex`.

## Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
python verify/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean
```
