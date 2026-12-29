# Erdős–Straus Conjecture Preprint Bundle (v1.3.0)

**Author:** 严伟 (Wei Yan) · `wioyensun@gmail.com`  
**Repository:** <https://github.com/wioyensun/erdos-straus-conjecture>  
**Zenodo Concept DOI:** [`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257)

Standalone bilingual (English & Simplified Chinese) A4 LaTeX preprints and Lean 4 formal artifact package covering:
1. **Lean 4.36.0 Formalization (`67/67` zero-`sorry` theorems)**: `56` Mathlib 4 lemmas across 12 families (Mordell-24 prime reduction, all `7/7` Salez equations, Bradford `f(p)`, engine invariants, 2–3 QR conspiracy, generalized `<2, 3>` subgroup & `q ≡ 7 (mod 8)` zero additive-avoidance theorems, and Dahan (2026) fixed-point-free involution & dual two-parameter iff criteria) + `10`-theorem raw-type `StatementAudit.lean` + `11` zero-Mathlib constructive executable soundness theorems (with explicit `0 < d && rem < d` anti-vacuity guard) compiled directly to native `es_verified_checker`.
2. **Heterogeneous Double-Checked Verification to `10^20` (and `10^19`)**:
   - `10^19`: `G_9(47)` and `G_9(31)` (`298,983,494` identical squares skipped; `9,859/9,859` legacy certs and `522,782/522,782` witnesses Lean-verified).
   - `10^20`: Orthogonal streaming `G_10(31, 47)` (`21.16 h`, `1.313×10^15 ints/s`, `3,825,584` primes) and Barrett-accelerated `G_10(47, 71)` (`20.58 h`, `1.350×10^15 ints/s`, `4,225,043` primes): **bit-for-bit identical `squares_skipped = 932,912,177`**, zero unresolved, identical champion `p = 93,111,194,519,588,931,841` (`min_e = 71`), `18/20` Top-20 overlap, **`8,050,627/8,050,627` combined `10^20` witnesses** and **`206,233/206,233` all-wheels composite certificates (`416` divisors `d <= 10^6`)** Lean-verified.
3. **Coppersmith/LLL Trivial Collapse & Sharp `rho = 1` Phase Cliff**: Anti-collapse window (`11/12` at `a=1`; `9/10` for `rho < 1` vs `0/10` for `rho >= 1`).
4. **Zero-Parameter QR Density & `5.5M`-Pair `10^8 → 10^18` Two-Track Crossover**: `C_q^{M24} / sqrt(ln M_q)` (`0.9836–1.0407` at `10^14`), two-track `P_tot` (`0.9795–1.0913` at `10^11`), and 16-core C `5,500,000`-pair crossover (`q = 23, 47, 71` all crossing below pure-QR decay by `10^18`; `0` violations of Theorem `#46`).

## Contents
- `erdos_straus_preprint.tex` / `erdos_straus_preprint.pdf` — Complete A4 manuscript (`v1.3.0`, English)
- `erdos_straus_preprint_zh.tex` / `erdos_straus_preprint_zh.pdf` — Complete A4 manuscript (`v1.3.0`, Simplified Chinese / 简体中文版)
- `references.bib` — Verified BibTeX bibliography (16 entries, incl. Dahan 2026)
- `figures/fig{1..4}*.pdf` — 4 publication-grade vector PDF figures
- `generate_figures.py` — Script that builds all 4 vector PDFs from `../data/`
- `verify_1e19_sample.py` — Zero-dependency Python 3 stdlib spot-check verifier (`0.40 s`)
- `build.ps1` / `Makefile` — Reproducible build scripts

### Formal Artifacts & Audit Data (Single Source of Truth)
To avoid duplicate copies in the repository tree, the Lean 4 sources and audit JSONs live in their canonical directories (and are packaged under `artifacts/` inside the standalone `erdos_straus_preprint_bundle.zip` asset attached to GitHub Releases):
- `../lean4/`: `erdos_straus_lemmas.lean` (`56` Mathlib 4 theorems across 12 families), `StatementAudit.lean` (`10` raw-type flagship theorems), `lean4_receipt.json` (`56/56`), `verified_checker/` (zero-Mathlib pure-`Init` executable checker, `11` soundness theorems with `0 < d && rem < d` guard and `--max-n` support), and `verified_checker_receipt.json`.
- `../data/`: `stage20_lean_native_audit.json`, `stage21_1e20_full_summary.json`, `stage21b_1e20_titans_anatomy.json`, `stage23_1e20_doublecheck_summary.json`, and `stage23_all_wheels_cert_audit.json`.

## Rebuild Instructions
- Windows PowerShell: `.\build.ps1` (builds both English & Simplified Chinese PDFs)
- Unix/Make: `make pdf` (English) | `make pdf-zh` (Simplified Chinese via `xelatex` + `bibtex`)
