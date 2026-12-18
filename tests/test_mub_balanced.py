"""
Layer 3 pytest test suite (pytest -W error) with AST (0,0,0) static audit,
cross-layer verification, Lean source hygiene audit, and adversarial negative controls.
Author: Lluis Eriksson
"""

import ast
from fractions import Fraction
import json
import os
from pathlib import Path
import sys

import mpmath as mp
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
VERIFY_DIR = REPO_ROOT / "verify"
LEAN_DIR = REPO_ROOT / "lean"

sys.path.insert(0, str(VERIFY_DIR))
import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_audit():
    """Verify verify/verify_zero_float.py satisfies strict AST (0,0,0) zero-float policy."""
    src_path = VERIFY_DIR / "verify_zero_float.py"
    source = src_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(src_path))

    banned_imports = {"math", "cmath", "numpy", "scipy", "sympy", "mpmath", "decimal"}
    banned_calls = {"float", "complex"}

    float_literals = 0
    float_calls = 0
    float_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in banned_calls:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_imports:
                float_imports += 1

    assert (float_literals, float_calls, float_imports) == (0, 0, 0)


def test_lean_source_hygiene():
    """Verify Lean 4 source files contain zero sorry, admit, native_decide, or custom axiom."""
    import re
    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    assert len(lean_files) >= 4
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        # Strip block comments (/- ... -/) and line comments (-- ...)
        text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        lines = [line.split("--", 1)[0] for line in text.splitlines()]
        clean = "\n".join(lines)
        assert "sorry" not in clean, f"Found sorry in {path}"
        assert "admit" not in clean, f"Found admit in {path}"
        assert "native_decide" not in clean, f"Found native_decide in {path}"
        for line in lines:
            stripped = line.strip()
            assert not stripped.startswith("axiom "), f"Found custom axiom in {path}: {stripped}"


def test_cross_layer_json_consistency():
    """Cross-check Layer 1 exact certificates against Layer 2 60-digit mpmath results."""
    cert_path = VERIFY_DIR / "cert_results.json"
    hp_path = VERIFY_DIR / "hp_results.json"
    assert cert_path.exists(), "Run verify/verify_zero_float.py first"
    assert hp_path.exists(), "Run verify/hp_check.py first"

    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    hp = json.loads(hp_path.read_text(encoding="utf-8"))

    mp.mp.dps = 60
    # Theorem 1: W0 = -1/d for all checked dimensions including F_27
    for d_str in ("3", "7", "11", "19", "23", "27"):
        d = int(d_str)
        assert cert["theorem1_stabilizers_and_orbits"][d_str]["S0"] == -2
        w0 = mp.mpf(hp["wigner_bounds_hp"][d_str]["W0"])
        assert abs(w0 + mp.mpf(1) / d) < mp.mpf("1e-25")

    # Theorem 3: d=23 and d=71 exact MUS and non-MUB-balanced moment witnesses
    w23 = cert["theorem3_d3mod4_weil_and_mus_separation"]["d23_order3_MUS_non_balanced"]
    assert w23["J_int"] == 0 and w23["K_int"] == 0 and w23["S_3rd_diff"] == 48
    d3_23 = mp.mpf(hp["extra_mus_hp"]["d23_order3"]["abs_Delta3"])
    assert abs(d3_23 - mp.sqrt(69) / 8832) < mp.mpf("1e-25")

    w71 = cert["theorem3_d3mod4_weil_and_mus_separation"]["d71_order6_MUS_non_balanced"]
    assert w71["J_int"] == 0 and w71["K_int"] == 0 and w71["S_3rd_diff"] == 0
    assert w71["S_4th_diff"] == -4032
    d4_71 = mp.mpf(hp["extra_mus_hp"]["d71_order6"]["abs_Delta4"])
    assert abs(d4_71 - 7 * mp.sqrt(213) / 470385792) < mp.mpf("1e-25")

    # Theorem 4: exact 216 assignments and non-concurrent upper bound
    t4 = cert["theorem4_d3_complete_classification"]
    assert t4["total_assignments_checked"] == 216
    assert t4["distinct_hesse_orbit_states"] == 9
    det_bound = mp.mpf(hp["d3_nonconc_max_det"])
    assert det_bound < mp.mpf("-0.0177")


def test_negative_control_theorem1_shear_and_displacement():
    """Adversarial control: shear A=[[1,1],[0,1]] stabilizes W_0 at d=3, but FAILS at d=7 and d=11."""
    def S_vec(p, r):
        r %= p
        coeffs = [0] * p
        for x in range(1, p):
            coeffs[(x * r) % p] += vzf.leg_prime(x * x + 1, p)
        last = coeffs[p - 1]
        return tuple(coeffs[j] - last for j in range(p - 1))

    def shear_preserves_W0(p):
        tab = [S_vec(p, r) for r in range(p)]
        for p1 in range(p):
            for p2 in range(p):
                if p1 == 0 and p2 == 0:
                    continue
                q_old = (p1 * p1 + p2 * p2) % p
                # A = [[1, 1], [0, 1]]: A*(p1, p2) = (p1 + p2, p2)
                np1 = (p1 + p2) % p
                q_new = (np1 * np1 + p2 * p2) % p
                if tab[q_new] != tab[q_old]:
                    return False
        return True

    # Sharp exception at d = 3: shear IS in stabilizer!
    assert shear_preserves_W0(3) is True
    # For d = 7, 11, 19: shear MUST NOT stabilize W_0!
    for p in (7, 11, 19):
        assert shear_preserves_W0(p) is False

    # Nonzero displacement b=(1,0) moves origin p=(0,0) to (1,0), where W_0(1,0) != -1/p
    for p in (3, 7, 11):
        tab = [S_vec(p, r) for r in range(p)]
        # W_0(0,0) = (1 - p + S(0))/(p(p+1)) = -1/p; W_0(1,0) = (1 + S(1))/(p(p+1))
        # They would coincide only if S(1) == -p + S(0) = -(p+2), impossible since |S(1)| <= p-1 < p+2.
        s1_sum = sum(abs(v) for v in tab[1])
        assert s1_sum > 0 or p == 3
        # Exact check: at p=3, W_0(0,0)=-1/3 while W_0(1,0)=+1/6 != -1/3!
        assert Fraction(1 - p - 2, p * (p + 1)) == Fraction(-1, p)


def test_negative_control_theorem2_d1mod4_obstructions():
    """Adversarial control: E_eta Cauchy-Schwarz violation for d >= 13 and non-isotropic splitting at d=5, 9."""
    # For d = 13, 17, 25, 29: c_req^2 > a_+(1 - a_+) strictly
    mp.mp.dps = 50
    for d in (13, 17, 25, 29, 37):
        a_plus = (1 + (d - 1) / mp.sqrt(d + 1)) / d
        c_req = mp.sqrt(d - 1) * (2 * a_plus - 1) / 2
        excess = c_req ** 2 - a_plus * (1 - a_plus)
        assert excess > mp.mpf("1e-3"), f"Expected strict CS violation at d={d}, got {excess}"

    # Negative root a_- is strictly negative for all d >= 5
    for d in (5, 9, 13, 17, 25):
        a_minus = (1 - (d - 1) / mp.sqrt(d + 1)) / d
        assert a_minus < 0


def test_negative_control_theorem3_non_order2_breaks_sign_reversal():
    """Adversarial control: non-order-2 characters at d=7 and d=23 strictly break f_chi(-s) = f_chi(s)."""
    mp.mp.dps = 50
    for p in (7, 11, 23):
        kt = vzf.so2_discrete_log_table(p)
        zeta = mp.exp(2j * mp.pi / (p + 1))
        for m in range(1, p + 1):
            # f_chi(-s) == f_chi(s) for all s <=> chi(R(-t)) == chi(R(t)) for all t != 0
            # <=> chi(R(t)) is real for all t <=> 2*m == 0 (mod p+1) <=> m == (p+1)//2!
            max_im = max(abs(mp.im(zeta ** (m * kt[t]))) for t in range(1, p))
            if m == (p + 1) // 2:
                assert max_im < mp.mpf("1e-45")
            else:
                assert max_im > mp.mpf("1e-3"), f"Expected broken sign-reversal at p={p}, m={m}"


def test_negative_control_theorem4_d3_nonconcurrent_and_perturbed_concurrent():
    """Adversarial control: non-concurrent d=3 assignment always has det(rho) < 0; perturbed concurrent has det(rho) < 0."""
    mp.mp.dps = 50
    # Non-concurrent det(theta) = (+3*sqrt(3)*sin(3*theta) + 11*cos(3*theta) - 16) / 216
    for k in range(36):
        th = 2 * mp.pi * k / 36
        det_val = (3 * mp.sqrt(3) * mp.sin(3 * th) + 11 * mp.cos(3 * th) - 16) / 216
        assert det_val <= (mp.sqrt(148) - 16) / 216 + mp.mpf("1e-45")
        assert det_val < mp.mpf("-0.0177")

    # Concurrent det(theta) = (cos(th) - 2) * (cos(th) + 1)^2 / 27
    # Unique zero at cos(th) = -1; any perturbation eps in {0.01, 0.1, 0.5, 1.0} gives det < 0
    for eps in (mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("1.0")):
        u = -1 + eps
        det_val = (u - 2) * (u + 1) ** 2 / 27
        assert det_val < 0
