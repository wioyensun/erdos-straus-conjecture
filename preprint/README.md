# Erdős–Straus Conjecture Preprint Bundle (v1.2.0)

**Author:** 严伟 (Wei Yan) · `wioyensun@gmail.com`  
**Repository:** <https://github.com/wioyensun/erdos-straus-conjecture>

Standalone A4 LaTeX preprint and Lean 4 formal artifact package covering:
1. **Lean 4.36.0 Formalization (`58/58` zero-`sorry` theorems)**: `47` Mathlib 4 lemmas (Mordell-24 prime reduction, all `7/7` Salez equations, Bradford `f(p)`, engine invariants, 2–3 QR conspiracy, generalized `<2, 3>` subgroup & `q ≡ 7 (mod 8)` zero additive-avoidance theorems, `q = 23` `32 ∣ M` instance) + `11` zero-Mathlib constructive executable soundness theorems compiled directly to native `es_verified_checker` (`41 ms` infinite-class cert audit + `3.6 s` full `10^19` witness check + `18.8 s` full `10^20` witness check).
2. **Audited Verification to `10^20` (Double-Checked to `10^19`)**: Heterogeneous `G_9(47)` and `G_9(31)` runs to `10^19` (`0` unresolved, `298,983,494` identical squares skipped, `9,859/9,859` composite certs, `522,782/522,782` Lean-verified witnesses) + streaming `G_10(31, 47)` hybrid 64/128-bit full run to `10^20` (`21.16 h`, `1.313×10^15 ints/s`, `3,825,584/3,825,584` Lean-verified witnesses, `3,094,080 > 2^64`, `0` unresolved) + 5-scale Titan invariance anatomy (`#1 p = 93,111,194,519,588,931,841`, `min_e = 71`).
3. **Coppersmith/LLL Trivial Collapse & Sharp `rho = 1` Phase Cliff**: Anti-collapse window (`11/12` at `a=1`; `9/10` for `rho < 1` vs `0/10` for `rho >= 1`).
4. **Zero-Parameter QR Density & `5.5M`-Pair `10^8 → 10^18` Two-Track Crossover**: `C_q^{M24} / sqrt(ln M_q)` (`0.9836–1.0407` at `10^14`), two-track `P_tot` (`0.9795–1.0913` at `10^11`), and 16-core C `5,500,000`-pair crossover (`q = 23, 47, 71` all crossing below pure-QR decay by `10^18`; `0` violations of Theorem `#46`).

## Contents
- `erdos_straus_preprint.tex` — Complete A4 LaTeX manuscript (`v1.2.0`, English)
- `erdos_straus_preprint_zh.tex` — Complete A4 XeLaTeX manuscript (`v1.2.0`, Simplified Chinese / 简体中文版)
- `references.bib` — Verified BibTeX bibliography (15 entries)
- `erdos_straus_preprint.pdf` — Compiled A4 PDF preprint (English)
- `erdos_straus_preprint_zh.pdf` — Compiled A4 PDF preprint (Simplified Chinese / 简体中文版)
- `figures/fig{1..4}*.pdf` — 4 publication-grade vector PDF figures (Fig. 4b updated to `10^8 → 10^18` 5.5M-pair crossover)
- `generate_figures.py` — Script that builds all 4 vector PDFs from `../data/`
- `verify_1e19_sample.py` — Zero-dependency Python 3 stdlib spot-check verifier (`10^19` Top 20 + Type-I overrides + 200 random `[5e18, 1e19]` + `10^20` Top 10 + 50 random `[5e19, 1e20]`, runs in `0.40 s`)
- `artifacts/erdos_straus_lemmas.lean` — Lean 4.36.0 + Mathlib 4 formal proof source (`47` theorems)
- `artifacts/lean4_receipt.json` — Verified kernel receipt with `#print axioms` whitelist output (`47/47`)
- `artifacts/verified_checker/` — Zero-Mathlib Lean 4.36.0 executable checker package (`11` soundness theorems, `--max-n` support)
- `artifacts/verified_checker_receipt.json` — Axiom audit receipt for `VerifiedChecker.Kernel`
- `artifacts/stage20_lean_native_audit.json` — Full `9,859/9,859` cert & `522,782/522,782` witness native audit results
- `artifacts/stage21_1e20_full_summary.json` — Full `[2, 10^20]` campaign & `3,825,584/3,825,584` Lean 4 audit summary
- `artifacts/stage21b_1e20_titans_anatomy.json` — Unbounded Top-9 `10^20` anatomy & 5-scale invariance
- `build.ps1` / `Makefile` — Reproducible build scripts

## Rebuild Instructions
- Windows PowerShell: `.\build.ps1`
- Unix/Make: `make pdf` (English) | `make pdf-zh` (Simplified Chinese via `xelatex` + `bibtex`)
