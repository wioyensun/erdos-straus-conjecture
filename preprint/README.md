# Erdős–Straus Conjecture Preprint Bundle

**Author:** 严伟 (Wei Yan) · `wioyensun@gmail.com`  
**Repository:** <https://github.com/wioyensun/erdos-straus-1e19>

Standalone A4 LaTeX preprint and Lean 4 formal artifact package covering:
1. **Lean 4.36.0 Formalization (`54/54` zero-`sorry` theorems)**: `43` Mathlib 4 lemmas (Mordell-24 prime reduction, all `7/7` Salez equations, Bradford `f(p)`, engine invariants, 2–3 QR conspiracy, pure-QR obstruction, `q = 7` zero additive avoidance) + `11` zero-Mathlib constructive executable soundness theorems compiled directly to native `es_verified_checker.exe` (`34 ms` infinite-class cert audit + `3.56 s` full `10^19` witness check).
2. **Audited Double-Checked Verification to `10^19`**: Heterogeneous `G_9(47)` and `G_9(31)` runs (`0` unresolved, `298,983,494` identical squares skipped, `9,859/9,859` composite reverse certificates, `522,782/522,782` Python/gmpy2 witness verification).
3. **Coppersmith/LLL Trivial Collapse & Sharp `rho = 1` Phase Cliff**: Anti-collapse window (`11/12` at `a=1`; `9/10` for `rho < 1` vs `0/10` for `rho >= 1`).
4. **Zero-Parameter QR Density & Unified Two-Track Additive-Avoidance Model**: `C_q^{M24} / sqrt(ln M_q)` (`0.9836–1.0407` at `10^14`), two-track `P_tot` (`0.9795–1.0913` at `10^11`), `l_1 < l_min(q)` deterministic lock-in, and trivial-QR (`r ≡ 1 mod q`) fat-tail resolution.

## Contents
- `erdos_straus_preprint.tex` — Complete A4 LaTeX manuscript
- `references.bib` — Verified BibTeX bibliography (15 entries)
- `erdos_straus_preprint.pdf` — Compiled A4 PDF preprint
- `figures/fig1_coppersmith_phase.pdf` — Figure 1 (vector PDF)
- `figures/fig2_qr_density_and_scaling.pdf` — Figure 2 (vector PDF)
- `figures/fig3_two_track_decomposition.pdf` — Figure 3 (vector PDF)
- `figures/fig4_trivial_qr_and_crossover.pdf` — Figure 4 (vector PDF)
- `generate_figures.py` — Script that builds all 4 vector PDFs from parent lab JSON files
- `verify_1e19_sample.py` — Zero-dependency Python 3 stdlib spot-check verifier (Top 20 + Top 3 Type-I overrides + 200 random primes in `[5e18, 1e19]`, runs in `0.28 s`)
- `artifacts/erdos_straus_lemmas.lean` — Lean 4.36.0 + Mathlib 4 formal proof source (43 theorems)
- `artifacts/lean4_receipt.json` — Verified kernel receipt with `#print axioms` whitelist output
- `artifacts/verified_checker/` — Zero-Mathlib Lean 4.36.0 executable checker package (11 soundness theorems, builds `es_verified_checker.exe`)
- `artifacts/verified_checker_receipt.json` — Axiom audit receipt for `VerifiedChecker.Kernel`
- `artifacts/stage20_lean_native_audit.json` — Full `9,859/9,859` cert & `522,782/522,782` witness native audit results
- `build.ps1` / `Makefile` — Reproducible build scripts

## Rebuild Instructions
- Windows PowerShell: `.\build.ps1`
- Unix/Make: `make pdf`
