"""
TeX parity, branding, prose-dash, and Lean-table verifier.
Parses real values from paper/main.tex and checks exact agreement with
verify/cert_results.json, verify/hp_results.json, and lean/AuditAxioms.lean.
Author: Lluis Eriksson
"""

import hashlib
import json
from pathlib import Path
import re

import mpmath as mp

REPO_ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = REPO_ROOT / "paper" / "main.tex"
CERT_PATH = REPO_ROOT / "verify" / "cert_results.json"
HP_PATH = REPO_ROOT / "verify" / "hp_results.json"
AXIOMS_PATH = REPO_ROOT / "lean" / "AuditAxioms.lean"


def main():
    tex = TEX_PATH.read_text(encoding="utf-8")
    cert_bytes = CERT_PATH.read_bytes()
    hp_bytes = HP_PATH.read_bytes()
    cert = json.loads(cert_bytes.decode("utf-8"))
    hp = json.loads(hp_bytes.decode("utf-8"))

    # 1. Branding & author gate: canonical 'Lluis Eriksson', zero accented Lluís / Llu\'is
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{i}s" not in tex, "Forbidden accented author spelling"

    # 2. Zero prose dashes (--, ---, en-dash, em-dash) anywhere in paper/main.tex
    assert "--" not in tex, "Found '--' in paper/main.tex"
    assert "\u2013" not in tex, "Found en-dash in paper/main.tex"
    assert "\u2014" not in tex, "Found em-dash in paper/main.tex"

    # 3. Single \documentclass integrity check
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"

    # 4. Exact SHA-256 digest parity between JSON artifacts and Appendix A
    cert_sha = hashlib.sha256(cert_bytes).hexdigest()
    hp_sha = hashlib.sha256(hp_bytes).hexdigest()
    assert cert_sha in tex, f"cert_results.json SHA-256 {cert_sha} missing from paper/main.tex"
    assert hp_sha in tex, f"hp_results.json SHA-256 {hp_sha} missing from paper/main.tex"

    # 5. Parse real witness values and numerical figures from paper/main.tex and cross-check
    mp.mp.dps = 50
    # Theorem 1: d=3 stabilizer 48 and orbit 9
    assert cert["theorem1_stabilizers_and_orbits"]["3"]["exhaustive_stab_PEC"] == 48
    assert cert["theorem1_stabilizers_and_orbits"]["3"]["orbit_size"] == 9
    assert re.search(r"order \$48", tex)
    assert re.search(r"orbit size \$9\$", tex)

    # Theorem 3: d=23 witness (S_AAB = -18, S_BBB = -66, diff = 48, Delta_3 approx 9.40514477e-4)
    w23 = cert["theorem3_d3mod4_weil_and_mus_separation"]["d23_order3_MUS_non_balanced"]
    assert w23["S_AAB"] == -18 and w23["S_BBB"] == -66 and w23["S_3rd_diff"] == 48
    assert "S_{AAB} = -18" in tex and "S_{BBB} = -66" in tex and "S_{AAB} - S_{BBB} = 48" in tex
    assert "g_{23} = R(2)" in tex and "g_{71} = R(9)" in tex
    m23 = re.search(r"\\frac\{\\sqrt\{69\}\}\{8832\}\s*\\approx\s*([0-9.]+)\s*\\times\s*10\^\{-4\}", tex)
    assert m23, "Could not parse d=23 Delta_3 decimal in paper/main.tex"
    val23_tex = mp.mpf(m23.group(1)) * mp.mpf("1e-4")
    val23_hp = mp.mpf(hp["extra_mus_hp"]["d23_order3"]["abs_Delta3"])
    assert abs(val23_tex - val23_hp) < mp.mpf("1e-11"), f"d=23 Delta_3 mismatch: {val23_tex} vs {val23_hp}"

    # Theorem 3: d=71 witness (S_AAB = S_BBB = -42, S_AAAB = 2772, S_ABBB = 2268, diff = -4032, Delta_4 approx 2.17186910e-7)
    w71 = cert["theorem3_d3mod4_weil_and_mus_separation"]["d71_order6_MUS_non_balanced"]
    assert w71["S_AAB"] == -42 and w71["S_BBB"] == -42
    assert w71["S_AAAB"] == 2772 and w71["S_ABBB"] == 2268 and w71["S_4th_diff"] == -4032
    assert "S_{AAB} = S_{BBB} = -42" in tex
    assert "S_{AAAB} = 2772" in tex and "S_{ABBB} = 2268" in tex and "S_{AAAB} - 3S_{ABBB} = -4032" in tex
    m71 = re.search(r"\\frac\{7\\sqrt\{213\}\}\{470385792\}\s*\\approx\s*([0-9.]+)\s*\\times\s*10\^\{-7\}", tex)
    assert m71, "Could not parse d=71 Delta_4 decimal in paper/main.tex"
    val71_tex = mp.mpf(m71.group(1)) * mp.mpf("1e-7")
    val71_hp = mp.mpf(hp["extra_mus_hp"]["d71_order6"]["abs_Delta4"])
    assert abs(val71_tex - val71_hp) < mp.mpf("1e-14"), f"d=71 Delta_4 mismatch: {val71_tex} vs {val71_hp}"

    # Theorem 4: d=3 non-concurrent bound < -0.01775
    m_d3 = re.search(r"\(\\sqrt\{148\}\s*-\s*16\)/216\s*<\s*(-[0-9.]+)", tex)
    assert m_d3, "Could not parse d=3 non-concurrent bound in paper/main.tex"
    d3_hp = mp.mpf(hp["d3_nonconc_max_det"])
    assert d3_hp < mp.mpf(m_d3.group(1)), f"d=3 bound not strict: {d3_hp} vs {m_d3.group(1)}"

    # 6. Lean theorem table 1-to-1 parity with lean/AuditAxioms.lean
    ax_lines = [ln.strip() for ln in AXIOMS_PATH.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("#print axioms")]
    assert len(ax_lines) == 18
    for ln in ax_lines:
        thm_short = ln.split(".")[-1].strip()
        escaped = thm_short.replace("_", r"\_")
        assert f"\\texttt{{{escaped}}}" in tex, f"Lean theorem {thm_short} missing from Table in paper/main.tex"

    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
