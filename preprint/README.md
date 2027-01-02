# Erdős–Straus Conjecture Preprint Bundle (v2.0.2)

**Author:** 严伟 (Wei Yan) · `wioyensun@gmail.com` · ORCID: [`0009-0008-1313-3546`](https://orcid.org/0009-0008-1313-3546)  
**Repository:** <https://github.com/wioyensun/erdos-straus-conjecture>  
**Zenodo Concept DOI:** [`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257)

Standalone bilingual (English & Simplified Chinese) A4 LaTeX preprints and Lean 4 formal artifact package covering:
1. **Lean 4.36.0 Formalization (`96/96` zero-`sorry` theorems)**: `85` Mathlib 4 lemmas across 15 families (Mordell-24, all `7/7` Salez equations, Bradford `f(p)`, engine invariants, 2–3 QR conspiracy, generalized `<2, 3>` subgroup, Dahan (2026) involution / Kneser stabilizer / dual criteria, finite-modulus covering impossibility meta-theorem, Dyachenko ED2 equivalence, and `< 2^84` 2-limb `mulmod128` / Barrett / GPU QR-mask soundness) + `21`-theorem raw-type `StatementAudit.lean` + `11` pure-`Init` executable soundness theorems (guarded by `0 < d && rem < d`) compiled directly to native `es_verified_checker`.
2. **Verified Computation to `10^21` (Orthogonal Dual-Wheel at `10^21`, Three-Way at `10^20`, Double-Check at `10^19`)**:
   - `10^19`: `G_9(47)` and `G_9(31)` (`298,983,494` identical squares skipped; `9,859/9,859` legacy certs and `522,782/522,782` witnesses Lean-verified).
   - `10^20`: CPU `G_10(31, 47)`, CPU `G_10(47, 71)`, and cloud NVIDIA L4 Hardware-ECC `G_10(47, 71)` (`4.05 h`, `6.861×10^15 ints/s`): three-way identical `squares_skipped = 932,912,177`, identical champion `p = 93,111,194,519,588,931,841` (`min_e = 71`), `14/14` counters & `20/20` Top-20 exact CPU↔L4 parity, `8,050,627/8,050,627` CPU witnesses Lean-verified.
   - `10^21`: Orthogonal dual-wheel cloud NVIDIA L4 Hardware-ECC V4 runs (`q_cascade = 16,000`): primary `G_10(47, 71)` (`26.92 GPU-h`, `1.032×10^16 ints/s`, `1,629,091` witnesses) and orthogonal `G_10(31, 47)` (`24.12 GPU-h`, `1.152×10^16 ints/s`, `1,473,504` witnesses) — **bit-for-bit identical `squares_skipped = 3,072,347,109` (`diff = 0`)**, `0` unresolved, union champion `804,131,519,032,507,436,521` (`min_e = 59`, Type II), **`3,102,595/3,102,595` witnesses**, **`1,422,570/1,422,570` composite wheel certs (`1,101` divisors `d <= 5×10^7`, `G_8 → G_9 → G_10`)**, and **`69,860/69,860` prime-filter certs (`q <= 16,000`)** Lean-verified, plus Stage 25D zero-code-sharing pure-Python/`gmpy2` micro-interval auditing (`40` windows, `157,481` `p ≡ 1 mod 24` primes, `0` missed on both wheels).
3. **Six-Scale (`10^10–10^21`) Titan Invariance, Coppersmith/LLL vs. Dyachenko Lattice Cliff, and Stages 26–28 Benchmarks**: `10^21` union Top 10 (`92.5%/87.5%` pure-QR, `65.6% = 59/90` CRT), `5.5M`-pair Kneser stabilizer census, Dahan `J_min` across `858,581` primes (`10^3→10^20`) & `126` unique 6-scale titans (`10^14–10^21`, `0` wild primes), and Bradford exact `S_1/S_2` to `10^9` (`1.871 → 2.368`).

## Contents
- `erdos_straus_preprint.tex` / `erdos_straus_preprint.pdf` — Complete A4 manuscript (`v2.0.2`, English master, zero Type 3 fonts, Table 8 pinned before References)
- `erdos_straus_preprint_zh.tex` / `erdos_straus_preprint_zh.pdf` — Complete A4 manuscript (`v2.0.2`, Simplified Chinese / 简体中文版, zero Type 3 fonts, Table 8 pinned before References)
- `references.bib` — Verified BibTeX bibliography (21 entries, incl. Pomerance–Weingartner 2025, Dahan 2026a/b, Trybushnyi 2026, Dyachenko 2025, Bradford 2026)
- `figures/fig{1..4}*.pdf` — 4 publication-grade vector PDF figures (TrueType/Type 0 fonts, zero Type 3)
- `generate_figures.py` — Script that builds all 4 vector PDFs from `../data/`
- `verify_1e19_sample.py` — Zero-dependency Python 3 stdlib spot-check verifier up to `10^21` (`0.40 s`, `20+3+10+10 = 43` embedded tuples)
- `build.ps1` / `Makefile` — Reproducible build scripts

## Rebuild Instructions
- Windows PowerShell: `.\build.ps1` (builds both English & Simplified Chinese PDFs)
- Unix/Make: `make pdf` (English) | `make pdf-zh` (Simplified Chinese via `xelatex` + `bibtex`)
