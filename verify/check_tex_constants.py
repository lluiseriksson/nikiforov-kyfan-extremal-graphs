"""Cross-check numerical constants, typography rules, and canonical author across
paper/main.tex, verify/verify_zero_float.py, and lean/NikiforovKyFan/Main.lean.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
TEX = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
ZF = (ROOT / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
LEAN = (ROOT / "lean" / "NikiforovKyFan" / "Main.lean").read_text(encoding="utf-8")
README = (ROOT / "README.md").read_text(encoding="utf-8")


def main():
    # 1. Canonical author check (zero accented i)
    assert r"\author{Lluis Eriksson}" in TEX, "Missing canonical author in main.tex"
    for label, txt in [("main.tex", TEX), ("README.md", README)]:
        assert "Lluís" not in txt, f"Accented author found in {label}"
        assert r"Llu\'is" not in txt and r"Llu\'{\i}s" not in txt, f"LaTeX-accented author in {label}"

    # 2. Zero double/em/en dashes in public prose
    for label, txt in [("main.tex", TEX), ("README.md", README)]:
        for bad in ["--", "\u2014", "\u2013"]:
            if bad in txt:
                # Allow CLI flags inside code blocks of README.md only
                if label == "README.md" and bad == "--":
                    for lineno, line in enumerate(txt.splitlines(), 1):
                        if "--" in line and not line.strip().startswith(("-", "```", "pytest", "python", "lake", "pdflatex")):
                            # Check if inside inline backticks
                            stripped = line
                            while "`" in stripped:
                                a = stripped.find("`")
                                b = stripped.find("`", a + 1)
                                if b == -1:
                                    break
                                stripped = stripped[:a] + stripped[b + 1 :]
                            assert "--" not in stripped, f"Prose '--' in {label}:{lineno}: {line}"
                else:
                    raise AssertionError(f"Forbidden dash {bad!r} found in {label}")

    # 3. Digit-for-digit constant cross-check across main.tex, verify_zero_float.py, Main.lean
    tex_and_lean_constants = [
        # Spectral gap thresholds
        "305", "152", "201", "100", "37", "18", "721", "324",
        # Budan-Fourier coefficients of P10(201+y, 100)
        "55735392798717712001", "167811215233125698010", "12421333185683952045",
        "350636386655928120", "5170397179952210", "45004632012252",
        "243660048210", "829752120", "1728045", "2010",
        # Shifted quartics Q1(4+t), Q2(16+t), and Lagrange quartic at k=t+6
        "81420", "177159", "95181", "19647", "1413",
        "1135776", "1131663", "182505", "10671", "213",
        "1360769", "3132500", "1288504", "191296", "9604",
        # Exact rational checks k=14, 15, E_6 cert, k=3 and k=4 thresholds
        "197", "226", "1837", "1944", "3189", "1225",
    ]
    for c in tex_and_lean_constants:
        assert c in TEX, f"Constant {c} missing from paper/main.tex"
        assert c in LEAN, f"Constant {c} missing from lean/NikiforovKyFan/Main.lean"

    # Cross-check Table 1 Rayleigh quotients, Table 2 bounds, and exact rational checks
    tex_and_zf_constants = [
        "400", "180", "456", "220", "594", "294", "650", "323",
        "285730", "142396", "616", "301", "742", "364", "836", "411", "902", "445",
        "305", "152", "201", "100", "37", "18", "721", "324",
        "81420", "177159", "95181", "19647", "1413",
        "1135776", "1131663", "182505", "10671", "213",
        "1360769", "3132500", "1288504", "191296", "9604",
        "197", "226", "1536", "625", "1837", "1944", "3189", "1225",
    ]
    for c in tex_and_zf_constants:
        assert c in TEX, f"Constant {c} missing from paper/main.tex"
        assert c in ZF, f"Constant {c} missing from verify/verify_zero_float.py"

    # Cross-check all 19 Table 2 decimal strings between main.tex, verify_zero_float.py, and Main.lean
    table2_q = [
        "3854101", "4464101", "4850855", "5109731", "5290860",
        "6097834", "6523945", "7822948", "8215864",
        "7661782", "9724636", "11798986", "13826882", "15860162",
        "17875475", "19893727", "21903307", "23914649", "25921179",
    ]
    for q in table2_q:
        dec = f"{int(q) // 1000000}.{int(q) % 1000000:06d}"
        assert dec in TEX, f"Table 2 decimal {dec} missing from paper/main.tex"
        assert q in ZF, f"Table 2 int {q} missing from verify/verify_zero_float.py"
        assert q in LEAN, f"Table 2 int {q} missing from lean/NikiforovKyFan/Main.lean"

    print(
        f"TEX_CONSTANTS_ALL_PASS ({len(tex_and_lean_constants)} TeX-Lean, "
        f"{len(tex_and_zf_constants)} TeX-ZeroFloat, {len(table2_q)} Table-2 constants cross-checked)"
    )


if __name__ == "__main__":
    main()
