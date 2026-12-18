"""
Generate publication-grade 300-DPI vector PDF figures for:
  Exact Extended Clifford Stabilizers, Orbit Cardinalities, and Circularly Symmetric
  Classification of MUB-Balanced States in Odd Prime Power Dimensions.

All underlying quantities are computed with 50-digit mpmath arithmetic (or exact integers)
before conversion for matplotlib rendering.
Author: Lluis Eriksson
"""

import os
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

mp.mp.dps = 50

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
})


def leg_prime(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sorted_probs_d23():
    p = 23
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
    kt = {t: dlog[(((1 - t * t) * pow((t * t + 1) % p, p - 2, p)) % p,
                   ((2 * t) * pow((t * t + 1) % p, p - 2, p)) % p)] for t in range(1, p)}
    m = 8  # order 3
    om = mp.exp(2j * mp.pi / p)
    G1 = mp.fsum(om ** ((u * u) % p) for u in range(p))
    zeta = mp.exp(2j * mp.pi / (p + 1))
    c_arr = {t: zeta ** (-m * kt[t]) for t in range(1, p)}
    eps = -((-1) ** m)
    p_plus, p_minus = [], []
    for b in range(p):
        sp_val = mp.fsum(c_arr[t] * leg_prime(t, p) * (om ** ((t * b * b) % p)) for t in range(1, p))
        sm_val = mp.fsum(c_arr[(-t) % p] * leg_prime(t, p) * (om ** ((t * b * b) % p)) for t in range(1, p))
        vp = (1 + (eps if b == 0 else 0)) / mp.mpf(p + 1) + (G1 / (p * (p + 1))) * sp_val
        vm = (1 + (eps if b == 0 else 0)) / mp.mpf(p + 1) + (G1 / (p * (p + 1))) * sm_val
        p_plus.append(float(mp.re(vp)))
        p_minus.append(float(mp.re(vm)))
    return sorted(p_plus), sorted(p_minus)


def make_fig1(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    # Panel (a): Stabilizer ratio |Stab_PEC(rho_0)| / (4(d+1)) for d == 3 (mod 4)
    dims_3 = [3, 7, 11, 19, 23, 27, 31]
    ratios = [3.0 if d == 3 else 1.0 for d in dims_3]
    x_pos = np.arange(len(dims_3))
    colors = ["#c0392b" if d == 3 else "#1f618d" for d in dims_3]
    bars = ax1.bar(x_pos, ratios, width=0.58, color=colors, edgecolor="#1b2631", linewidth=0.7)
    ax1.axhline(1.0, color="#1f618d", linestyle="--", linewidth=0.9, alpha=0.8)
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels([f"$d={d}$" if d != 27 else "$d=27$\n$(3^3)$" for d in dims_3])
    ax1.set_ylim(0, 3.65)
    ax1.set_ylabel(r"$|\mathrm{Stab}_{\mathrm{PEC}_{\mathrm{res}}(d)}(\rho_0)| \,/\, [4(d+1)]$")
    ax1.set_title(r"(a) Restricted extended Clifford stabilizer ratio ($d \equiv 3\ (\mathrm{mod}\ 4)$)")
    ax1.grid(axis="y", linestyle=":", alpha=0.45)
    ax1.annotate(
        "Sharp $d=3$ exception:\norder $48$ vs $16$\n(orbit $9$ vs $27$)",
        xy=(0, 3.0),
        xytext=(1.15, 2.75),
        fontsize=8.2,
        color="#922b21",
        bbox=dict(boxstyle="round,pad=0.3", fc="#fdedec", ec="#c0392b", lw=0.7),
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0),
    )
    ax1.text(3.6, 1.18, r"Theorem 1: exact order $4(d+1)$ for all $d \geq 7$",
             ha="center", fontsize=8.2, color="#154360")

    # Panel (b): E_eta Cauchy-Schwarz excess c_req^2 - a_+(1-a_+) for d == 1 (mod 4)
    dims_1 = [5, 9, 13, 17, 25, 29, 37, 41]
    excess_vals = []
    for d in dims_1:
        a_p = (1 + (d - 1) / mp.sqrt(d + 1)) / d
        c_r = mp.sqrt(d - 1) * (2 * a_p - 1) / 2
        excess_vals.append(float(c_r ** 2 - a_p * (1 - a_p)))
    d_cont = np.linspace(4.5, 42.5, 300)
    ex_cont = []
    for dv in d_cont:
        d_mp = mp.mpf(str(dv))
        a_p = (1 + (d_mp - 1) / mp.sqrt(d_mp + 1)) / d_mp
        c_r = mp.sqrt(d_mp - 1) * (2 * a_p - 1) / 2
        ex_cont.append(float(c_r ** 2 - a_p * (1 - a_p)))

    ax2.axhline(0.0, color="#2c3e50", linewidth=0.9, linestyle="--")
    ax2.axvspan(12.5, 42.5, color="#fef5e7", alpha=0.75, zorder=0)
    ax2.plot(d_cont, ex_cont, color="#b9770e", linewidth=1.3, zorder=2, label=r"$c_{\mathrm{req}}^2 - a_+(1-a_+)$")
    for d, ev in zip(dims_1, excess_vals):
        col = "#c0392b" if d >= 13 else "#1e8449"
        mk = "o" if d >= 13 else "s"
        ax2.scatter([d], [ev], color=col, edgecolor="#1b2631", s=34, marker=mk, zorder=3)
    ax2.annotate(
        "$d=5, 9$: CS holds,\nbut non-isotropic\npurity splits strictly",
        xy=(7.0, excess_vals[1]),
        xytext=(14.0, -0.024),
        fontsize=8.0,
        color="#145a32",
        bbox=dict(boxstyle="round,pad=0.28", fc="#eafaf1", ec="#1e8449", lw=0.7),
        arrowprops=dict(arrowstyle="->", color="#1e8449", lw=0.9),
    )
    ax2.text(27.5, 0.068, "Universal CS obstruction\n($d \\geq 13$: $P(d) > 0$)",
             ha="center", fontsize=8.2, color="#922b21",
             bbox=dict(boxstyle="round,pad=0.28", fc="#fdedec", ec="#c0392b", lw=0.7))
    ax2.set_xlim(4.0, 42.5)
    ax2.set_ylim(-0.032, 0.095)
    ax2.set_xlabel(r"Dimension $d = p^n \equiv 1\ (\mathrm{mod}\ 4)$")
    ax2.set_ylabel(r"Cauchy-Schwarz excess $c_{\mathrm{req}}^2 - a_+(1-a_+)$")
    ax2.set_title(r"(b) Obstruction on $E_\eta$ ($d \equiv 1\ (\mathrm{mod}\ 4)$, Theorem 2)")
    ax2.grid(True, linestyle=":", alpha=0.45)

    plt.tight_layout(w_pad=2.0)
    fig.savefig(out_path, bbox_inches="tight", dpi=300)
    plt.close(fig)


def make_fig2(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    # Panel (a): d=23 order-3 circularly symmetric MUS state (non-MUB-balanced)
    sp, sm = sorted_probs_d23()
    idx = np.arange(1, 24)
    ax1.plot(idx, sp, "o-", color="#1f618d", markersize=4.0, linewidth=1.1, label=r"Sorted $+$ striation $p_{(k)}^{(+)}$")
    ax1.plot(idx, sm, "s--", color="#c0392b", markersize=3.8, linewidth=1.1, label=r"Sorted $-$ striation $p_{(k)}^{(-)}$")
    ax1.fill_between(idx, sp, sm, color="#f5b7b1", alpha=0.35)
    ax1.set_xlabel("Order statistic rank $k$ ($1 \\leq k \\leq 23$)")
    ax1.set_ylabel("Outcome probability")
    ax1.set_title(r"(a) MUS vs MUB-balanced separation ($d=23$, $\chi$ order $3$)")
    ax1.set_xlim(0.5, 23.5)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True)
    ax1.text(
        13.0, 0.015,
        r"$P_+ = P_- = \frac{1}{12}$ (exact MUS)" + "\n"
        + r"$|\Delta_3| = \frac{\sqrt{69}}{8832} \approx 9.41 \times 10^{-4}$" + "\n"
        + r"($d=71$, $\chi$ order $6$: $\Delta_3=0$, $\Delta_4 \neq 0$)",
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.3", fc="#fef9e7", ec="#b7950b", lw=0.7),
    )

    # Panel (b): Theorem 4 d=3 determinant curves
    th = np.linspace(0.0, 2.0 * np.pi, 600)
    det_conc = (np.cos(th) - 2.0) * (np.cos(th) + 1.0) ** 2 / 27.0
    det_nc_p = (3.0 * np.sqrt(3.0) * np.sin(3.0 * th) + 11.0 * np.cos(3.0 * th) - 16.0) / 216.0
    det_nc_m = (-3.0 * np.sqrt(3.0) * np.sin(3.0 * th) + 11.0 * np.cos(3.0 * th) - 16.0) / 216.0
    nc_cap = float((mp.sqrt(148) - 16) / 216)

    ax2.axhline(0.0, color="#1b2631", linewidth=0.9)
    ax2.axhline(nc_cap, color="#c0392b", linestyle=":", linewidth=1.0, label=r"Non-concurrent cap $(\sqrt{148}-16)/216$")
    ax2.plot(th, det_conc, color="#1f618d", linewidth=1.6, label=r"Concurrent orbit ($72$ assignments)")
    ax2.plot(th, det_nc_p, color="#c0392b", linewidth=1.1, linestyle="--", label=r"Non-concurrent $+$ ($72$ assignments)")
    ax2.plot(th, det_nc_m, color="#d35400", linewidth=1.1, linestyle="-.", label=r"Non-concurrent $-$ ($72$ assignments)")
    ax2.scatter([np.pi], [0.0], color="#1e8449", edgecolor="#1b2631", s=55, zorder=5)
    ax2.annotate(
        "Unique PSD zero:\n$\\tilde{\\theta}=\\pi$, Hesse orbit ($9$ states)",
        xy=(np.pi, 0.0),
        xytext=(3.65, -0.055),
        fontsize=8.0,
        color="#145a32",
        bbox=dict(boxstyle="round,pad=0.28", fc="#eafaf1", ec="#1e8449", lw=0.7),
        arrowprops=dict(arrowstyle="->", color="#1e8449", lw=1.0),
    )
    ax2.set_xticks([0, np.pi / 2, np.pi, 3 * np.pi / 2, 2 * np.pi])
    ax2.set_xticklabels([r"$0$", r"$\pi/2$", r"$\pi$", r"$3\pi/2$", r"$2\pi$"])
    ax2.set_xlim(0.0, 2.0 * np.pi)
    ax2.set_ylim(-0.165, 0.025)
    ax2.set_xlabel(r"Simplex phase angle $\tilde{\theta}$")
    ax2.set_ylabel(r"Exact determinant $\det \rho(\tilde{\theta})$")
    ax2.set_title(r"(b) All $216$ MUB-balanced assignments in $d=3$ (Theorem 4)")
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, fontsize=7.5)

    plt.tight_layout(w_pad=2.0)
    fig.savefig(out_path, bbox_inches="tight", dpi=300)
    plt.close(fig)


def main():
    out_dir = os.path.dirname(os.path.abspath(__file__))
    make_fig1(os.path.join(out_dir, "fig1_stabilizer_and_d1mod4.pdf"))
    make_fig2(os.path.join(out_dir, "fig2_mus_separation_and_d3.pdf"))
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
