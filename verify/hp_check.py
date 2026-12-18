"""
High-precision (50-digit mpmath) independent verifier (Layer 2) for:
  Exact Extended Clifford Stabilizers, Orbit Cardinalities, and Circularly Symmetric
  Classification of MUB-Balanced States in Odd Prime Power Dimensions.

Author: Lluis Eriksson
"""

import hashlib
import json
import os
import mpmath as mp

mp.mp.dps = 60


def leg_prime(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def f27_add(a, b):
    return ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3, (a[2] + b[2]) % 3)


def f27_mul(a, b):
    r = [0, 0, 0, 0, 0]
    for i in range(3):
        for j in range(3):
            r[i + j] = (r[i + j] + a[i] * b[j]) % 3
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
    return s[0]


def f27_leg(a):
    if a == (0, 0, 0):
        return 0
    return 1 if f27_pow(a, 13) == (1, 0, 0) else -1


def check_wigner_bounds_hp():
    res = {}
    for p in (3, 7, 11, 19, 23):
        om = mp.exp(2j * mp.pi / p)
        S = {}
        for r in range(p):
            val = mp.fsum(leg_prime(x * x + 1, p) * (om ** ((x * r) % p)) for x in range(1, p))
            assert abs(mp.im(val)) < mp.mpf("1e-50")
            S[r] = mp.re(val)
        W0 = (1 - p + S[0]) / (p * (p + 1))
        assert abs(W0 + mp.mpf(1) / p) < mp.mpf("1e-52")
        W_nz = [(1 + S[r]) / (p * (p + 1)) for r in range(1, p)]
        max_abs_nz = max(abs(w) for w in W_nz)
        assert max_abs_nz <= mp.mpf(1) / (p + 1) + mp.mpf("1e-52")
        # Purity check: sum_{(q,r)} W(q,r)^2 == 1/p
        # Circle of radius r != 0 has p+1 points; origin has 1 point
        sum_w = W0 + (p + 1) * mp.fsum(W_nz)
        sum_w2 = W0 ** 2 + (p + 1) * mp.fsum(w ** 2 for w in W_nz)
        assert abs(sum_w - 1) < mp.mpf("1e-50")
        assert abs(sum_w2 - mp.mpf(1) / p) < mp.mpf("1e-50")
        res[str(p)] = {
            "W0": mp.nstr(W0, 30),
            "max_abs_W_nonzero": mp.nstr(max_abs_nz, 30),
            "bound_1_over_d_plus_1": mp.nstr(mp.mpf(1) / (p + 1), 30),
            "sum_W_err": mp.nstr(abs(sum_w - 1), 10),
            "purity_err": mp.nstr(abs(sum_w2 - mp.mpf(1) / p), 10),
        }

    # Non-prime d = 27 = 3^3
    elems27 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    nz27 = [e for e in elems27 if e != (0, 0, 0)]
    om3 = mp.exp(2j * mp.pi / 3)
    one27 = (1, 0, 0)
    S27 = {}
    for r in elems27:
        val = mp.fsum(f27_leg(f27_add(f27_mul(x, x), one27)) * (om3 ** f27_tr(f27_mul(x, r))) for x in nz27)
        assert abs(mp.im(val)) < mp.mpf("1e-50")
        S27[r] = mp.re(val)
    W0_27 = (1 - 27 + S27[(0, 0, 0)]) / (27 * 28)
    assert abs(W0_27 + mp.mpf(1) / 27) < mp.mpf("1e-52")
    W_nz_27 = [(1 + S27[r]) / (27 * 28) for r in nz27]
    max_nz_27 = max(abs(w) for w in W_nz_27)
    assert max_nz_27 <= mp.mpf(1) / 28 + mp.mpf("1e-52")
    sum_w_27 = W0_27 + 28 * mp.fsum(W_nz_27)
    sum_w2_27 = W0_27 ** 2 + 28 * mp.fsum(w ** 2 for w in W_nz_27)
    assert abs(sum_w_27 - 1) < mp.mpf("1e-50")
    assert abs(sum_w2_27 - mp.mpf(1) / 27) < mp.mpf("1e-50")
    res["27"] = {
        "W0": mp.nstr(W0_27, 30),
        "max_abs_W_nonzero": mp.nstr(max_nz_27, 30),
        "bound_1_over_d_plus_1": mp.nstr(mp.mpf(1) / 28, 30),
        "sum_W_err": mp.nstr(abs(sum_w_27 - 1), 10),
        "purity_err": mp.nstr(abs(sum_w2_27 - mp.mpf(1) / 27), 10),
    }
    return res


def check_d1mod4_hp():
    # Direct 50-digit verification of E_eta non-isotropic purities at d = 5 and d = 9
    out = {}

    def run_d(d, p, tr_fn, mul_fn, add_fn, sq_fn):
        a = (1 + (d - 1) / mp.sqrt(d + 1)) / d
        c = mp.sqrt(d - 1) * (2 * a - 1) / 2
        im = mp.sqrt(a * (1 - a) - c * c)
        alpha = mp.sqrt(a)
        beta = (c + 1j * im) / alpha
        psi = [beta / mp.sqrt(d - 1) for _ in range(d)]
        psi[0] = alpha
        om = mp.exp(2j * mp.pi / p)
        P_inf = mp.fsum(abs(z) ** 4 for z in psi)
        P_0 = mp.fsum(
            abs(mp.fsum((om ** ((-tr_fn(mul_fn(m, x))) % p)) * psi[x] for x in range(d)) / mp.sqrt(d)) ** 4
            for m in range(d)
        )
        target = mp.mpf(2) / (d + 1)
        assert abs(P_inf - target) < mp.mpf("1e-50")
        assert abs(P_0 - target) < mp.mpf("1e-50")
        P_rs = []
        for r in range(1, d):
            Pr = mp.fsum(
                abs(mp.fsum((om ** ((-tr_fn(add_fn(mul_fn(r, sq_fn(x)), mul_fn(m, x)))) % p)) * psi[x] for x in range(d)) / mp.sqrt(d)) ** 4
                for m in range(d)
            )
            P_rs.append(Pr)
        dev = max(abs(x - target) for x in P_rs)
        return a, c, dev

    a5, c5, dev5 = run_d(5, 5, lambda x: x % 5, lambda x, y: (x * y) % 5, lambda x, y: (x + y) % 5, lambda x: (x * x) % 5)
    exact_dev5 = 2 * mp.sqrt(5) * (4 * mp.sqrt(6) - 9) / 75
    assert abs(dev5 - exact_dev5) < mp.mpf("1e-50")

    def add9(u, v): return 3 * ((u // 3 + v // 3) % 3) + (u % 3 + v % 3) % 3
    def mul9(u, v):
        a_, b_ = u % 3, u // 3
        c_, d_ = v % 3, v // 3
        return 3 * ((a_ * d_ + b_ * c_) % 3) + (a_ * c_ - b_ * d_) % 3
    def tr9(u): return (2 * (u % 3)) % 3

    a9, c9, dev9 = run_d(9, 3, tr9, mul9, add9, lambda x: mul9(x, x))
    exact_dev9 = 4 * (13 - 4 * mp.sqrt(10)) / 135
    assert abs(dev9 - exact_dev9) < mp.mpf("1e-50")

    out["d5"] = {
        "a_plus": mp.nstr(a5, 30),
        "c_req": mp.nstr(c5, 30),
        "purity_dev": mp.nstr(dev5, 30),
        "closed_form_err": mp.nstr(abs(dev5 - exact_dev5), 10),
    }
    out["d9"] = {
        "a_plus": mp.nstr(a9, 30),
        "c_req": mp.nstr(c9, 30),
        "purity_dev": mp.nstr(dev9, 30),
        "closed_form_err": mp.nstr(abs(dev9 - exact_dev9), 10),
    }
    return out


def check_extra_mus_hp():
    def run_p(p, order_char):
        def mul(z1, z2):
            return ((z1[0] * z2[0] - z1[1] * z2[1]) % p, (z1[0] * z2[1] + z1[1] * z2[0]) % p)
        s1 = [(a, b) for a in range(p) for b in range(p) if (a * a + b * b) % p == 1]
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
        dlog = {}
        cur = (1, 0)
        for k in range(p + 1):
            dlog[cur] = k
            cur = mul(cur, gen)
        kt = {t: dlog[(((1 - t * t) * pow((t * t + 1) % p, p - 2, p)) % p, ((2 * t) * pow((t * t + 1) % p, p - 2, p)) % p)] for t in range(1, p)}
        m = (p + 1) // order_char
        om = mp.exp(2j * mp.pi / p)
        G1 = mp.fsum(om ** ((u * u) % p) for u in range(p))
        zeta = mp.exp(2j * mp.pi / (p + 1))
        c_arr = {t: zeta ** (-m * kt[t]) for t in range(1, p)}
        eps = -((-1) ** m)
        p_plus = []
        p_minus = []
        for b in range(p):
            sp_val = mp.fsum(c_arr[t] * leg_prime(t, p) * (om ** ((t * b * b) % p)) for t in range(1, p))
            sm_val = mp.fsum(c_arr[(-t) % p] * leg_prime(t, p) * (om ** ((t * b * b) % p)) for t in range(1, p))
            vp = (1 + (eps if b == 0 else 0)) / mp.mpf(p + 1) + (G1 / (p * (p + 1))) * sp_val
            vm = (1 + (eps if b == 0 else 0)) / mp.mpf(p + 1) + (G1 / (p * (p + 1))) * sm_val
            assert abs(mp.im(vp)) < mp.mpf("1e-50") and abs(mp.im(vm)) < mp.mpf("1e-50")
            p_plus.append(mp.re(vp))
            p_minus.append(mp.re(vm))
        P2_p = mp.fsum(x ** 2 for x in p_plus)
        P2_m = mp.fsum(x ** 2 for x in p_minus)
        target = mp.mpf(2) / (p + 1)
        assert abs(P2_p - target) < mp.mpf("1e-50") and abs(P2_m - target) < mp.mpf("1e-50")
        P3_diff = mp.fsum(x ** 3 for x in p_plus) - mp.fsum(x ** 3 for x in p_minus)
        P4_diff = mp.fsum(x ** 4 for x in p_plus) - mp.fsum(x ** 4 for x in p_minus)
        max_sorted_diff = max(abs(a - b) for a, b in zip(sorted(p_plus), sorted(p_minus)))
        return P2_p, P2_m, P3_diff, P4_diff, max_sorted_diff

    P2_23p, P2_23m, d3_23, d4_23, msd_23 = run_p(23, 3)
    exact_d3_23 = mp.sqrt(69) / 8832
    assert abs(abs(d3_23) - exact_d3_23) < mp.mpf("1e-50")

    P2_71p, P2_71m, d3_71, d4_71, msd_71 = run_p(71, 6)
    exact_d4_71 = 7 * mp.sqrt(213) / 470385792
    assert abs(d3_71) < mp.mpf("1e-50")
    assert abs(abs(d4_71) - exact_d4_71) < mp.mpf("1e-50")

    return {
        "d23_order3": {
            "P2_plus": mp.nstr(P2_23p, 30),
            "P2_minus": mp.nstr(P2_23m, 30),
            "abs_Delta3": mp.nstr(abs(d3_23), 30),
            "exact_Delta3_err": mp.nstr(abs(abs(d3_23) - exact_d3_23), 10),
            "max_sorted_prob_diff": mp.nstr(msd_23, 30),
        },
        "d71_order6": {
            "P2_plus": mp.nstr(P2_71p, 30),
            "P2_minus": mp.nstr(P2_71m, 30),
            "abs_Delta3": mp.nstr(abs(d3_71), 10),
            "abs_Delta4": mp.nstr(abs(d4_71), 30),
            "exact_Delta4_err": mp.nstr(abs(abs(d4_71) - exact_d4_71), 10),
            "max_sorted_prob_diff": mp.nstr(msd_71, 30),
        },
    }


def main():
    out = {
        "wigner_bounds_hp": check_wigner_bounds_hp(),
        "d1mod4_E_eta_hp": check_d1mod4_hp(),
        "extra_mus_hp": check_extra_mus_hp(),
        "d3_nonconc_max_det": mp.nstr((mp.sqrt(148) - 16) / 216, 30),
    }
    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, "hp_results.json")
    payload = json.dumps(out, indent=2, sort_keys=True)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(payload + "\n")
    digest = hashlib.sha256((payload + "\n").encode("utf-8")).hexdigest()
    print(f"HP_RESULTS_SHA256={digest}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()

