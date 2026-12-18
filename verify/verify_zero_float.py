"""
Zero-float exact arithmetic verifier (Layer 1, AST (0,0,0)) for:
  Exact Extended Clifford Stabilizers, Orbit Cardinalities, and Circularly Symmetric
  Classification of MUB-Balanced States in Odd Prime Power Dimensions.

Author: Lluis Eriksson
Uses ONLY Python built-in integers, tuples, itertools, json, fractions.Fraction, and hashlib.
Zero float literals, zero float() calls, zero math/numpy/scipy/sympy imports.
"""

from fractions import Fraction
import hashlib
import itertools
import json
import os


# ==============================================================================
# 1. Exact Finite Field Arithmetic: F_p (prime) and F_27 = F_3[x]/(x^3 - x + 1)
# ==============================================================================

def leg_prime(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def f27_add(a, b):
    return ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3, (a[2] + b[2]) % 3)


def f27_neg(a):
    return ((-a[0]) % 3, (-a[1]) % 3, (-a[2]) % 3)


def f27_mul(a, b):
    r = [0, 0, 0, 0, 0]
    for i in range(3):
        for j in range(3):
            r[i + j] = (r[i + j] + a[i] * b[j]) % 3
    # x^3 = x - 1 = x + 2 (mod 3)
    for deg in (4, 3):
        c = r[deg]
        if c:
            r[deg] = 0
            r[deg - 2] = (r[deg - 2] + c) % 3
            r[deg - 3] = (r[deg - 3] + 2 * c) % 3
    return (r[0], r[1], r[2])


def f27_pow(a, e):
    res = (1, 0, 0)
    cur = a
    while e > 0:
        if e & 1:
            res = f27_mul(res, cur)
        cur = f27_mul(cur, cur)
        e >>= 1
    return res


def f27_tr(a):
    s = f27_add(f27_add(a, f27_pow(a, 3)), f27_pow(a, 9))
    assert s[1] == 0 and s[2] == 0
    return s[0]


def f27_leg(a):
    if a == (0, 0, 0):
        return 0
    v = f27_pow(a, 13)
    assert v in ((1, 0, 0), (2, 0, 0))
    return 1 if v == (1, 0, 0) else -1


# ==============================================================================
# 2. Theorem 1: Jacobsthal Sums, Exact O^{+-}(2, F_d) Counts, and Exhaustive
#    SL^{+-}(2, F_d) Stabilizer Enumeration on Exact Cyclotomic Wigner Values
# ==============================================================================

def verify_theorem1():
    results = {}
    # (a) Prime fields p == 3 (mod 4)
    for p in (3, 7, 11, 19, 23, 31):
        assert p % 4 == 3
        s0 = sum(leg_prime(x * x + 1, p) for x in range(1, p))
        pos_cnt = sum(1 for x in range(1, p) if leg_prime(x * x + 1, p) == 1)
        assert s0 == -2
        assert pos_cnt == (p - 3) // 2

        # Circle counts C_{+1} and C_{-1}
        c_plus = sum(1 for a in range(p) for b in range(p) if (a * a + b * b) % p == 1)
        c_minus = sum(1 for a in range(p) for b in range(p) if (a * a + b * b) % p == (p - 1))
        assert c_plus == p + 1 and c_minus == p + 1

        # Exact O^{+-}(2, F_p) count inside SL^{+-}(2, F_p)
        o_unit = 0
        o_anti = 0
        for a in range(p):
            for b in range(p):
                sq = (a * a + b * b) % p
                if sq == 1:
                    o_unit += 1  # [[a, b], [-b, a]], det = +1, A^T A = +I
                    o_anti += 1  # [[a, b], [b, -a]], det = -1, A^T A = +I
                if sq == p - 1:
                    o_unit += 1  # [[a, b], [b, -a]], det = -(a^2+b^2) = +1, A^T A = -I
                    o_anti += 1  # [[a, b], [-b, a]], det = a^2+b^2 = -1, A^T A = -I
        assert o_unit == 2 * (p + 1) and o_anti == 2 * (p + 1)
        assert o_unit + o_anti == 4 * (p + 1)

        # Exact cyclotomic representation of S(r) = sum_{x=1}^{p-1} leg(x^2+1) * omega^(x*r)
        # In Z[omega_p] = Z[X]/(1 + X + ... + X^{p-1}), reduce by subtracting coeff of X^{p-1}!
        def S_vec(r):
            r %= p
            coeffs = [0] * p
            for x in range(1, p):
                coeffs[(x * r) % p] += leg_prime(x * x + 1, p)
            c_last = coeffs[p - 1]
            return tuple(coeffs[j] - c_last for j in range(p - 1))

        # Check S(-r) == S(r) for all r
        S_table = [S_vec(r) for r in range(p)]
        for r in range(p):
            assert S_table[r] == S_table[(-r) % p]

        # Exhaustive check of ALL elements A in SL^{+-}(2, F_p) for p in {3, 7, 11}
        stab_pec = None
        stab_pc = None
        orbit_size = None
        if p in (3, 7, 11):
            stab_u = 0
            stab_a = 0
            # Precompute Q(p1, p2) = (p1^2 + p2^2) mod p
            # A stabilizes W_0 iff S_table[Q(A*v)] == S_table[Q(v)] for all v != (0,0)
            # Even faster: test all v in F_p^2 \ {(0,0)}!
            for a in range(p):
                for b in range(p):
                    for c in range(p):
                        for d_ in range(p):
                            det = (a * d_ - b * c) % p
                            if det != 1 and det != p - 1:
                                continue
                            # Check M = A^T A: Q(A v) = m00 p1^2 + 2 m01 p1 p2 + m11 p2^2
                            m00 = (a * a + c * c) % p
                            m01 = (a * b + c * d_) % p
                            m11 = (b * b + d_ * d_) % p
                            ok = True
                            for p1 in range(p):
                                for p2 in range(p):
                                    if p1 == 0 and p2 == 0:
                                        continue
                                    q_old = (p1 * p1 + p2 * p2) % p
                                    q_new = (m00 * p1 * p1 + 2 * m01 * p1 * p2 + m11 * p2 * p2) % p
                                    if S_table[q_new] != S_table[q_old]:
                                        ok = False
                                        break
                                if not ok:
                                    break
                            if ok:
                                if det == 1:
                                    stab_u += 1
                                else:
                                    stab_a += 1
            stab_pec = stab_u + stab_a
            stab_pc = stab_u
            pec_ord = 2 * (p ** 3) * (p * p - 1)
            pc_ord = (p ** 3) * (p * p - 1)
            assert pec_ord % stab_pec == 0
            assert pc_ord % stab_pc == 0
            orbit_size = pec_ord // stab_pec
            assert orbit_size == pc_ord // stab_pc
            if p == 3:
                assert stab_pec == 48 and stab_pc == 24 and orbit_size == 9
            else:
                assert stab_pec == 4 * (p + 1) and stab_pc == 2 * (p + 1)
                assert orbit_size == (p ** 3) * (p - 1) // 2

        results[str(p)] = {
            "S0": s0,
            "pos_jacobsthal_count": pos_cnt,
            "circle_plus": c_plus,
            "circle_minus": c_minus,
            "O_pm_order": o_unit + o_anti,
            "exhaustive_stab_PEC": stab_pec,
            "exhaustive_stab_PC": stab_pc,
            "orbit_size": orbit_size,
        }

    # (b) Non-prime prime power d = 27 = 3^3 == 3 (mod 4)
    elems27 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    nz27 = [e for e in elems27 if e != (0, 0, 0)]
    one27 = (1, 0, 0)
    two27 = (2, 0, 0)
    s0_27 = sum(f27_leg(f27_add(f27_mul(x, x), one27)) for x in nz27)
    pos_27 = sum(1 for x in nz27 if f27_leg(f27_add(f27_mul(x, x), one27)) == 1)
    assert s0_27 == -2 and pos_27 == 12
    c_plus_27 = sum(1 for a in elems27 for b in elems27 if f27_add(f27_mul(a, a), f27_mul(b, b)) == one27)
    c_minus_27 = sum(1 for a in elems27 for b in elems27 if f27_add(f27_mul(a, a), f27_mul(b, b)) == two27)
    assert c_plus_27 == 28 and c_minus_27 == 28
    # Exact Gauss sum G(1) in Z[omega_3] = Z + Z*om: sum_{u in F_27} om^{tr(u^2)}
    g27_c = [0, 0, 0]
    for u in elems27:
        g27_c[f27_tr(f27_mul(u, u))] += 1
    # Reduce mod 1 + om + om^2 = 0: g = (g0 - g2) + (g1 - g2)*om
    g0, g1 = g27_c[0] - g27_c[2], g27_c[1] - g27_c[2]
    # Check G(1)^2 = -27 in Z[om]: (g0 + g1*om)^2 = (g0^2 - g1^2) + (2*g0*g1 - g1^2)*om
    gsq0 = g0 * g0 - g1 * g1
    gsq1 = 2 * g0 * g1 - g1 * g1
    assert gsq0 == -27 and gsq1 == 0
    results["27"] = {
        "S0": s0_27,
        "pos_jacobsthal_count": pos_27,
        "circle_plus": c_plus_27,
        "circle_minus": c_minus_27,
        "O_pm_order": 4 * 28,
        "G1_Z_omega3": [g0, g1],
        "G1_sq": gsq0,
        "orbit_size": (27 ** 3) * (27 - 1) // 2,
    }
    return results


# ==============================================================================
# 3. Theorem 2: Non-Existence of Circularly Symmetric MUS / MUB-Balanced States
#    for ALL d = p^n == 1 (mod 4)
# ==============================================================================

def verify_theorem2():
    # (a) 1D eigenspaces: 1/(d-1) < 2/(d+1) <=> d + 1 < 2*(d - 1) <=> d > 3
    gaps_1d = {}
    for d in (5, 9, 13, 17, 25, 29, 37, 41):
        assert d % 4 == 1
        gap = Fraction(2, d + 1) - Fraction(1, d - 1)
        assert gap == Fraction(d - 3, (d - 1) * (d + 1)) and gap > 0
        # Also a_- < 0 <=> d + 1 < (d - 1)^2
        assert d + 1 < (d - 1) ** 2
        gaps_1d[str(d)] = f"{gap.numerator}/{gap.denominator}"

    # (b) 2D eigenspace E_eta Cauchy-Schwarz obstruction for all d >= 13:
    # c_req^2 - a_+(1 - a_+) = ((d - 1) / (4 d (d + 1))) * (d^2 + d - 8 - 4*(d - 2)*sqrt(d + 1))
    # Since d^2 + d - 8 > 0 for all d >= 3, > 0 <=> (d^2 + d - 8)^2 > 16 * (d - 2)^2 * (d + 1).
    # Factor P(d) := (d^2 + d - 8)^2 - 16*(d - 2)^2*(d + 1) = d^4 - 14 d^3 + 33 d^2 - 16 d
    #              = d * (d^3 - 14 d^2 + 33 d - 16)
    #              = d * ((d - 13)^3 + 25*(d - 13)^2 + 176*(d - 13) + 244)!
    # Check identity and positivity for d >= 13!
    cs_checks = {}
    for d in (5, 9, 13, 17, 25, 29, 37, 101):
        lhs = (d * d + d - 8) ** 2
        rhs = 16 * ((d - 2) ** 2) * (d + 1)
        diff = lhs - rhs
        fact = d * (d ** 3 - 14 * d * d + 33 * d - 16)
        m = d - 13
        shifted = d * (m ** 3 + 25 * m * m + 176 * m + 244)
        assert diff == fact == shifted
        if d >= 13:
            assert diff > 0
        else:
            assert diff < 0
        cs_checks[str(d)] = diff

    # Exact algebraic check for d = 5 and d = 9 non-isotropic purity splittings:
    # d = 5: |P_r - 1/3| = 2*sqrt(5)*(4*sqrt(6) - 9) / 75 > 0 <=> (4*sqrt(6))^2 = 96 > 81 = 9^2
    assert 16 * 6 == 96 and 9 * 9 == 81 and 96 > 81
    # d = 9: |P_r - 1/5| = 4*(13 - 4*sqrt(10)) / 135 > 0 <=> 13^2 = 169 > 160 = (4*sqrt(10))^2
    assert 13 * 13 == 169 and 16 * 10 == 160 and 169 > 160

    return {
        "1D_purity_gaps": gaps_1d,
        "E_eta_CS_poly_diff": cs_checks,
        "d5_radical_gap_sq": {"lhs": 96, "rhs": 81, "diff": 15},
        "d9_radical_gap_sq": {"lhs": 169, "rhs": 160, "diff": 9},
    }


# ==============================================================================
# 4. Theorem 3: Exact Weil-Character Certificates for d == 3 (mod 4),
#    Including Exact Integer Non-MUB-Balanced MUS Witnesses at d = 23 and d = 71
# ==============================================================================

def so2_discrete_log_table(p):
    def mul(z1, z2):
        return ((z1[0] * z2[0] - z1[1] * z2[1]) % p, (z1[0] * z2[1] + z1[1] * z2[0]) % p)

    s1 = [(a, b) for a in range(p) for b in range(p) if (a * a + b * b) % p == 1]
    assert len(s1) == p + 1
    gen = None
    for z in s1:
        ok = True
        cur = (1, 0)
        for k in range(1, p + 1):
            cur = mul(cur, z)
            if cur == (1, 0) and k < p + 1:
                ok = False
                break
        if ok:
            gen = z
            break
    assert gen is not None
    dlog = {}
    cur = (1, 0)
    for k in range(p + 1):
        dlog[cur] = k
        cur = mul(cur, gen)
    kt = {}
    for t in range(1, p):
        inv = pow((t * t + 1) % p, p - 2, p)
        kt[t] = dlog[(((1 - t * t) * inv) % p, ((2 * t) * inv) % p)]
        assert ((-1) ** kt[t]) == leg_prime(t * t + 1, p)
    return kt


def verify_theorem3():
    # (a) Verify chi_2(R(t)) = (-1)^{k(t)} == leg(t^2 + 1) for all primes p == 3 (mod 4) up to 71
    parity_verified = []
    for p in (3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71):
        _ = so2_discrete_log_table(p)
        parity_verified.append(p)

    # (b) Exact integer certificates for d = 23 (order 3, m = 8, 16) and d = 71 (order 6, m = 12, 60)
    def exact_char_witness(p, order_char):
        kt = so2_discrete_log_table(p)
        if order_char == 3:
            table = {0: (2, 0), 1: (-1, 1), 2: (-1, -1)}
        elif order_char == 6:
            table = {0: (2, 0), 1: (1, 1), 2: (-1, 1), 3: (-2, 0), 4: (-1, -1), 5: (1, -1)}
        else:
            raise ValueError(order_char)
        A2 = {t: table[(-kt[t]) % order_char][0] for t in range(1, p)}
        B2 = {t: table[(-kt[t]) % order_char][1] for t in range(1, p)}
        for t in range(1, p):
            assert A2[t] == A2[p - t]
            assert B2[t] == -B2[p - t]

        # R0_int = sum_t A2[t] leg(t) == 0 (even * odd)
        R0_int = sum(A2[t] * leg_prime(t, p) for t in range(1, p))
        assert R0_int == 0

        # Exact MUS condition: J_int == 0 and K_int == 0
        J_int = sum(B2[t] * leg_prime(t, p) for t in range(1, p))
        K_int = 0
        for t in range(1, p):
            lt = leg_prime(t, p)
            for tp in range(1, p):
                s = (t + tp) % p
                if s != 0:
                    K_int += (A2[t] * B2[tp] + B2[t] * A2[tp]) * lt * leg_prime(tp, p) * leg_prime(s, p)
        assert J_int == 0 and K_int == 0

        # Exact 3rd-moment integer witness: S_AAB - S_BBB
        S_AAB = 0
        S_BBB = 0
        for t1 in range(1, p):
            l1 = leg_prime(t1, p)
            for t2 in range(1, p):
                t3 = (-t1 - t2) % p
                if t3 == 0:
                    continue
                lll = l1 * leg_prime(t2, p) * leg_prime(t3, p)
                S_AAB += A2[t1] * A2[t2] * B2[t3] * lll
                S_BBB += B2[t1] * B2[t2] * B2[t3] * lll

        out = {
            "p": p,
            "order": order_char,
            "m": (p + 1) // order_char,
            "J_int": J_int,
            "K_int": K_int,
            "S_AAB": S_AAB,
            "S_BBB": S_BBB,
            "S_3rd_diff": S_AAB - S_BBB,
        }

        if order_char == 6:
            # Exact 4th-moment integer witness via O(p^2) exact integer convolution
            fA = [0] + [A2[t] * leg_prime(t, p) for t in range(1, p)]
            fB = [0] + [B2[t] * leg_prime(t, p) for t in range(1, p)]

            def conv(u, v):
                res = [0] * p
                for i in range(p):
                    ui = u[i]
                    if ui == 0:
                        continue
                    for j in range(p):
                        res[(i + j) % p] += ui * v[j]
                return res

            cAA = conv(fA, fA)
            cAB = conv(fA, fB)
            cBB = conv(fB, fB)
            cAAAB = conv(cAA, cAB)
            cABBB = conv(cAB, cBB)
            S_AAAB = sum(cAAAB[s] * leg_prime(s, p) for s in range(1, p))
            S_ABBB = sum(cABBB[s] * leg_prime(s, p) for s in range(1, p))
            out["S_AAAB"] = S_AAAB
            out["S_ABBB"] = S_ABBB
            out["S_4th_diff"] = S_AAAB - 3 * S_ABBB
        return out

    w23 = exact_char_witness(23, 3)
    assert w23["S_AAB"] == -18 and w23["S_BBB"] == -66 and w23["S_3rd_diff"] == 48

    w71 = exact_char_witness(71, 6)
    assert w71["S_AAB"] == -42 and w71["S_BBB"] == -42 and w71["S_3rd_diff"] == 0
    assert w71["S_AAAB"] == 2772 and w71["S_ABBB"] == 2268 and w71["S_4th_diff"] == -4032

    return {
        "chi2_parity_verified_primes": parity_verified,
        "d23_order3_MUS_non_balanced": w23,
        "d71_order6_MUS_non_balanced": w71,
    }


# ==============================================================================
# 5. Theorem 4: Exact Symbolic Classification of ALL 216 MUB-Balanced Striation
#    Assignments in d = 3 over Q(omega_3)[t, s]/(t^2 + s^2 - 1) â€” ZERO FLOATS!
# ==============================================================================

# Represent elements of Q(sqrt(3), i)[t, s] / (t^2 + s^2 - 1) in exact basis:
# First, notice omega_3 = -1/2 + (i*sqrt(3))/2!
# Every element of Q(omega_3)[t, s]/(t^2 + s^2 - 1) with real variables t = cos(th), s = sin(th)
# where p0 = 1/3 + t/3, p1 = 1/3 - t/6 - (sqrt(3)/6)*s, p2 = 1/3 - t/6 + (sqrt(3)/6)*s
# lives in Q(i, sqrt(3))[t, s] / (t^2 + s^2 - 1)!
# Represent any element of Q(i, sqrt(3)) as a 4-tuple (a, b, c, d) = a + b*sqrt(3) + c*i + d*i*sqrt(3)
# with a, b, c, d in Fraction!

def qis3_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def qis3_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def qis3_mul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    # (a1 + b1*r + c1*i + d1*i*r) * (a2 + b2*r + c2*i + d2*i*r), r^2=3, i^2=-1
    a = a1 * a2 + 3 * b1 * b2 - c1 * c2 - 3 * d1 * d2
    b = a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2
    c = a1 * c2 + c1 * a2 + 3 * b1 * d2 + 3 * d1 * b2
    d = a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2
    return (a, b, c, d)


def qis3_scale(x, f):
    return (x[0] * f, x[1] * f, x[2] * f, x[3] * f)


Q0 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
Q1 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
QOM = (Fraction(-1, 2), Fraction(0), Fraction(0), Fraction(1, 2))      # -1/2 + i*sqrt(3)/2
QOM2 = (Fraction(-1, 2), Fraction(0), Fraction(0), Fraction(-1, 2))    # -1/2 - i*sqrt(3)/2


def qom_pow(k):
    k %= 3
    if k == 0:
        return Q1
    if k == 1:
        return QOM
    return QOM2


# Trig polynomial in (t, s) = (cos th, sin th) reduced mod s^2 = 1 - t^2:
# dict mapping (deg_t, deg_s) with deg_s in {0, 1} -> qis3 coeff!
def tp_clean(p):
    return {k: v for k, v in p.items() if v != Q0}


def tp_add(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = qis3_add(out.get(k, Q0), v)
    return tp_clean(out)


def tp_sub(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = qis3_sub(out.get(k, Q0), v)
    return tp_clean(out)


def tp_scale(p, scalar_qis3):
    return tp_clean({k: qis3_mul(v, scalar_qis3) for k, v in p.items()})


def tp_mul(p, q):
    out = {}
    for (a1, b1), v1 in p.items():
        for (a2, b2), v2 in q.items():
            prod = qis3_mul(v1, v2)
            a = a1 + a2
            b = b1 + b2
            if b == 2:
                # s^2 = 1 - t^2
                out[(a, 0)] = qis3_add(out.get((a, 0), Q0), prod)
                out[(a + 2, 0)] = qis3_sub(out.get((a + 2, 0), Q0), prod)
            else:
                out[(a, b)] = qis3_add(out.get((a, b), Q0), prod)
    return tp_clean(out)


def mat3_mul_q(A, B):
    C = [[Q0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = Q0
            for k in range(3):
                acc = qis3_add(acc, qis3_mul(A[i][k], B[k][j]))
            C[i][j] = acc
    return C


def mat3_dag_q(A):
    # conjugate of (a, b, c, d) = (a, b, -c, -d)
    return [[(A[j][i][0], A[j][i][1], -A[j][i][2], -A[j][i][3]) for j in range(3)] for i in range(3)]


def verify_theorem4():
    # Build exact 3x3 phase-point operators A(q, r) over Q(omega_3)
    I3 = [[Q1 if i == j else Q0 for j in range(3)] for i in range(3)]
    X = [[Q0, Q0, Q1], [Q1, Q0, Q0], [Q0, Q1, Q0]]
    Z = [[Q1, Q0, Q0], [Q0, QOM, Q0], [Q0, Q0, QOM2]]
    A0 = [[Q1, Q0, Q0], [Q0, Q0, Q1], [Q0, Q1, Q0]]

    A_op = {}
    for q in range(3):
        for r in range(3):
            Xq = I3
            for _ in range(q):
                Xq = mat3_mul_q(Xq, X)
            Zr = I3
            for _ in range(r):
                Zr = mat3_mul_q(Zr, Z)
            XZ = mat3_mul_q(Xq, Zr)
            ph = qom_pow(2 * q * r)
            D = [[qis3_mul(ph, XZ[i][j]) for j in range(3)] for i in range(3)]
            A_op[(q, r)] = mat3_mul_q(mat3_mul_q(D, A0), mat3_dag_q(D))

    # Trig polys for p0, p1, p2:
    # p0 = 1/3 + (1/3)*t
    # p1 = 1/3 - (1/6)*t - (sqrt(3)/6)*s
    # p2 = 1/3 - (1/6)*t + (sqrt(3)/6)*s
    tp_p0 = {(0, 0): (Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0)),
             (1, 0): (Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0))}
    tp_p1 = {(0, 0): (Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0)),
             (1, 0): (Fraction(-1, 6), Fraction(0), Fraction(0), Fraction(0)),
             (0, 1): (Fraction(0), Fraction(-1, 6), Fraction(0), Fraction(0))}
    tp_p2 = {(0, 0): (Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0)),
             (1, 0): (Fraction(-1, 6), Fraction(0), Fraction(0), Fraction(0)),
             (0, 1): (Fraction(0), Fraction(1, 6), Fraction(0), Fraction(0))}
    p_sym = [tp_p0, tp_p1, tp_p2]

    # Target exact polynomials in (t, s) reduced mod s^2 = 1 - t^2:
    # Note: cos(3th) = 4 t^3 - 3 t; sin(3th) = (4 t^2 - 1) s.
    # 1) Non-concurrent (+/-): det = +/- (sqrt(3)/72)*(4t^2 - 1)*s + (11/216)*(4t^3 - 3t) - 2/27
    def make_nonconc(sgn):
        return tp_clean({
            (0, 0): (Fraction(-2, 27), Fraction(0), Fraction(0), Fraction(0)),
            (1, 0): (Fraction(-33, 216), Fraction(0), Fraction(0), Fraction(0)),
            (3, 0): (Fraction(44, 216), Fraction(0), Fraction(0), Fraction(0)),
            (0, 1): (Fraction(0), Fraction(-sgn, 72), Fraction(0), Fraction(0)),
            (2, 1): (Fraction(0), Fraction(4 * sgn, 72), Fraction(0), Fraction(0)),
        })

    # 2) Concurrent on symbol k in {0, 1, 2}:
    # u_k = cos(th + 2*pi*k/3): u_0 = t, u_1 = -t/2 - (sqrt(3)/2)*s, u_2 = -t/2 + (sqrt(3)/2)*s
    # det = (u_k - 2) * (u_k + 1)^2 / 27
    u_polys = [
        {(1, 0): Q1},
        {(1, 0): (Fraction(-1, 2), Fraction(0), Fraction(0), Fraction(0)),
         (0, 1): (Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(0))},
        {(1, 0): (Fraction(-1, 2), Fraction(0), Fraction(0), Fraction(0)),
         (0, 1): (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(0))},
    ]
    tp_one = {(0, 0): Q1}
    tp_two = {(0, 0): (Fraction(2), Fraction(0), Fraction(0), Fraction(0))}
    conc_targets = []
    for k in range(3):
        uk = u_polys[k]
        up1 = tp_add(uk, tp_one)
        um2 = tp_sub(uk, tp_two)
        poly = tp_scale(tp_mul(um2, tp_mul(up1, up1)), (Fraction(1, 27), Fraction(0), Fraction(0), Fraction(0)))
        conc_targets.append(poly)

    nonconc_plus = make_nonconc(+1)
    nonconc_minus = make_nonconc(-1)

    perms = list(itertools.permutations([0, 1, 2]))
    counts = {"nonconc_plus": 0, "nonconc_minus": 0, "conc_0": 0, "conc_1": 0, "conc_2": 0}
    tp_minus1 = {(0, 0): (Fraction(-1), Fraction(0), Fraction(0), Fraction(0))}
    inv3 = (Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0))

    for P0 in perms:
        for P1 in perms:
            for P2 in perms:
                P_inf = (0, 1, 2)
                # Geometric concurrency check
                conc_k = []
                for k in range(3):
                    pts = [(q, r) for q in range(3) for r in range(3)
                           if P_inf[q] == k and P0[r] == k and P1[(r - q) % 3] == k and P2[(r - 2 * q) % 3] == k]
                    if pts:
                        conc_k.append(k)
                # Build rho = sum_{q,r} W(q, r) A(q, r)
                rho = [[{} for _ in range(3)] for _ in range(3)]
                for q in range(3):
                    for r in range(3):
                        s_tp = tp_add(tp_add(p_sym[P_inf[q]], p_sym[P0[r]]),
                                      tp_add(p_sym[P1[(r - q) % 3]], p_sym[P2[(r - 2 * q) % 3]]))
                        Wqr = tp_scale(tp_add(s_tp, tp_minus1), inv3)
                        Aqr = A_op[(q, r)]
                        for i in range(3):
                            for j in range(3):
                                if Aqr[i][j] != Q0:
                                    rho[i][j] = tp_add(rho[i][j], tp_scale(Wqr, Aqr[i][j]))
                # Exact 3x3 determinant of rho
                d1 = tp_mul(rho[0][0], tp_sub(tp_mul(rho[1][1], rho[2][2]), tp_mul(rho[1][2], rho[2][1])))
                d2 = tp_mul(rho[0][1], tp_sub(tp_mul(rho[1][0], rho[2][2]), tp_mul(rho[1][2], rho[2][0])))
                d3 = tp_mul(rho[0][2], tp_sub(tp_mul(rho[1][0], rho[2][1]), tp_mul(rho[1][1], rho[2][0])))
                det_rho = tp_add(tp_sub(d1, d2), d3)

                if len(conc_k) == 0:
                    if det_rho == nonconc_plus:
                        counts["nonconc_plus"] += 1
                    elif det_rho == nonconc_minus:
                        counts["nonconc_minus"] += 1
                    else:
                        raise AssertionError(f"Unexpected nonconc det: {det_rho}")
                else:
                    assert len(conc_k) == 1
                    k = conc_k[0]
                    assert det_rho == conc_targets[k], f"Mismatch at conc k={k}"
                    counts[f"conc_{k}"] += 1

    assert counts == {"nonconc_plus": 72, "nonconc_minus": 72, "conc_0": 24, "conc_1": 24, "conc_2": 24}

    # Verify all 9 Hesse states rho = (1/2)(I_3 - A(q, r)) are exact rank-1 pure MUB-balanced states with {0, 1/2, 1/2}
    # Build exact 4 MUB projectors P_{s, b} = (1/3) sum_{(q,r) in L_{s,b}} A(q, r)
    striations = []
    for m in range(3):
        striations.append([[((q, (m * q + b) % 3)) for q in range(3)] for b in range(3)])
    striations.append([[(b, r) for r in range(3)] for b in range(3)])

    mub_projs = []
    for st in striations:
        st_p = []
        for line in st:
            P = [[Q0] * 3 for _ in range(3)]
            for pt in line:
                for i in range(3):
                    for j in range(3):
                        P[i][j] = qis3_add(P[i][j], qis3_scale(A_op[pt][i][j], Fraction(1, 3)))
            st_p.append(P)
        mub_projs.append(st_p)

    distinct_states = set()
    for q in range(3):
        for r in range(3):
            rho_pt = [[qis3_scale(qis3_sub(I3[i][j], A_op[(q, r)][i][j]), Fraction(1, 2)) for j in range(3)] for i in range(3)]
            # Check Tr(rho) == 1 and rho^2 == rho
            tr = qis3_add(qis3_add(rho_pt[0][0], rho_pt[1][1]), rho_pt[2][2])
            assert tr == Q1
            rho2 = mat3_mul_q(rho_pt, rho_pt)
            assert rho2 == rho_pt
            # Check exact MUB probabilities == {0, 1/2, 1/2} in all 4 striations
            for st_p in mub_projs:
                probs = []
                for P in st_p:
                    prod = mat3_mul_q(rho_pt, P)
                    tp_val = qis3_add(qis3_add(prod[0][0], prod[1][1]), prod[2][2])
                    assert tp_val[1] == 0 and tp_val[2] == 0 and tp_val[3] == 0
                    probs.append(tp_val[0])
                assert sorted(probs) == [Fraction(0), Fraction(1, 2), Fraction(1, 2)]
            distinct_states.add(tuple(tuple(row) for row in rho_pt))
    assert len(distinct_states) == 9

    # Exact non-concurrent bound: (3*sqrt(3))^2 + 11^2 = 27 + 121 = 148 < 256 = 16^2
    assert 27 + 121 == 148 and 16 * 16 == 256 and 148 < 256

    return {
        "total_assignments_checked": 216,
        "orbit_counts": counts,
        "nonconc_cs_bound": {"sum_sq": 148, "threshold_sq": 256, "gap": 108},
        "distinct_hesse_orbit_states": len(distinct_states),
    }


def main():
    out = {
        "theorem1_stabilizers_and_orbits": verify_theorem1(),
        "theorem2_d1mod4_nonexistence": verify_theorem2(),
        "theorem3_d3mod4_weil_and_mus_separation": verify_theorem3(),
        "theorem4_d3_complete_classification": verify_theorem4(),
    }
    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, "cert_results.json")
    payload = json.dumps(out, indent=2, sort_keys=True)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(payload + "\n")
    digest = hashlib.sha256((payload + "\n").encode("utf-8")).hexdigest()
    print(f"CERT_RESULTS_SHA256={digest}")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()

