# Erdős–Straus Conjecture Research Project / 埃尔德什–施特劳斯猜想研究项目

[![Linux Reproducibility CI](https://github.com/wioyensun/erdos-straus-conjecture/actions/workflows/reproduce.yml/badge.svg)](https://github.com/wioyensun/erdos-straus-conjecture/actions/workflows/reproduce.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25713257.svg)](https://doi.org/10.5281/zenodo.25713257)

**[English](#english) | [简体中文](#简体中文)**

**Author / 作者**: Wei Yan (严伟) · `wioyensun@gmail.com` · ORCID: [`0009-0008-1313-3546`](https://orcid.org/0009-0008-1313-3546)  
**Repository / 公开仓库**: <https://github.com/wioyensun/erdos-straus-conjecture>  
**Zenodo Concept DOI**: [`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257)

---

## English

An open experimental-mathematics, formal-verification, and computational-number-theory repository investigating the open **Erdős–Straus conjecture**, which asserts that for every integer `n >= 2` there exist positive integers `x, y, z` such that:

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}, \qquad n \ge 2,\quad x, y, z \in \mathbb{Z}_{>0}.
$$

Release **`v2.0.2`** integrates **Lean 4.36.0** formal verification (**`96/96`** zero-`sorry` theorems + **`21/21`** raw-type `StatementAudit.lean`), **three-way cross-architecture `10^20` verification** (CPU + cloud NVIDIA L4 hardware ECC), **orthogonal dual-wheel hardware-ECC NVIDIA L4 verification to `10^21`** (`G_10(47, 71)` and `G_10(31, 47)`, bit-for-bit identical **`3,072,347,109`** squares skipped with `diff = 0`, **`3,102,595/3,102,595`** witnesses, **`1,422,570/1,422,570`** composite wheel certs across all `1,101` divisors `d <= 5×10^7` from `G_8` through `G_10`, and **`69,860/69,860`** prime-filter certs `q <= 16,000` Lean 4 verified, plus **Stage 25D** zero-code-sharing pure-Python/`gmpy2` micro-interval auditing across `40` `10^21` windows with `0` missed primes), **tracked V4 CUDA source** (`src/cuda/stage24_l4_cuda_v4.cu`), **6-scale (`10^10–10^21`) titan QR/CRT invariance**, **exact shifted Coppersmith/LLL vs. Dyachenko lattice phase-transition analysis**, **Kneser stabilizer `5.5M`-pair census**, **Dahan dual-branch search depth `J_min` (`10^3 -> 10^21`)**, and **Bradford exact `S_1/S_2` to `10^9`**.

### Repository Layout

```text
erdos-straus-conjecture/
├── reproduce.py               # Cross-platform one-command verifier (stdlib-only Python 3, Win/Linux/macOS)
├── requirements.txt           # Pinned Python dependencies for analysis, plotting, and preprint build
├── CITATION.cff               # CFF 1.2.0 citation metadata (v2.0.2, ORCID, Zenodo Concept & Version DOIs)
├── .zenodo.json               # Automated CERN/Zenodo archival metadata
├── preprint/                  # Standalone A4 preprints (v2.0.2: EN & ZH A4 PDFs, LaTeX, Bib, 4 vector figs)
├── lean4/                     # Standalone Lean 4.36.0 project: Mathlib 4 (85/85), StatementAudit.lean (21 thms),
│                              # and pure-Init checker (11/11, guarded by 0 < d && rem < d)
│   ├── lakefile.toml          # Locked to Mathlib 4 v4.36.0
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lake-manifest.json     # Full dependency hash lockfile
│   ├── erdos_straus_lemmas.lean
│   ├── StatementAudit.lean    # Standalone raw-type audit restating 21 flagship theorems
│   └── verified_checker/      # Zero-Mathlib pure-Init executable verifier (es_verified_checker, --max-n)
├── src/
│   ├── c/                     # Cross-platform 64/128-bit C sieves (stage14–stage28),
│   │                          # audit_composite_kills.c (--all-wheels 50M / --primes-up-to 16000), Makefile
│   ├── cuda/                  # V4 CUDA L4 hardware-ECC engine (stage24_l4_cuda_v4.cu; 13-base MR, host CPU-emulate self-test)
│   └── python/                # Experiment scripts, Stage 24–28 orchestrators/audits, Stage 25D microslice audit
├── data/                      # Aggregated JSON/CSV/TSV outputs (Stages 1–28, dual-wheel & cert receipts)
└── archive_runtime/           # Local runtime cache (.bin wheels, .exe binaries, CUDA L4 lab; .gitignore'd)
```

### Key Milestones (`v2.0.2`, Stages 1–28)

| Pillar | Core Result | Epistemic Status |
| :--- | :--- | :--- |
| **Lean 4 Formalization** | **`96 / 96`** zero-`sorry` theorems (`85` Mathlib 4 across `15` families incl. Mordell-24, all `7/7` Salez eqs., `2`–`3` QR conspiracy, `<2,3>` subgroup, Dahan (2026) involution/Kneser stabilizer/dual criteria, finite-covering impossibility meta-theorem, Dyachenko ED2 equivalence, and `< 2^84` 2-limb `mulmod128`/Barrett/QR-mask soundness + `11` pure-`Init` executable soundness theorems with `0 < d && rem < d` guards) + **`21/21`** raw-type `StatementAudit.lean` + CI `Lean.collectAxioms` (100% decls) & built-in `leanchecker` `.olean` kernel replay | Unconditional machine-checked proof (standard axiom whitelist only) |
| **Dual-Wheel `[2, 10^21]` L4 ECC (Stage 25)** | Primary `G_10(47, 71)` (`200/200` shards + `4` overlaps, `26.92 GPU-h`, `1.032×10^16 ints/s`, `1,629,091` solved) + Orthogonal `G_10(31, 47)` (`200/200` shards + `2` overlaps, `24.12 GPU-h`, `1.152×10^16 ints/s`, `1,473,504` solved): **identical `squares_skipped = 3,072,347,109` (`diff = 0`)**, **`0` unresolved**, union post-cascade champion `804,131,519,032,507,436,521` (`min_e = 59`, Type II; killed in `G_10(47,71)` by Lean certs `d ∈ {13277, 92939}`), **`3,102,595/3,102,595` witnesses**, **`1,422,570/1,422,570` wheel certs (`1,101` divisors `d <= 5×10^7`, `G_8 → G_9 → G_10`)**, and **`69,860/69,860` prime-filter certs (`q <= 16,000`)** Lean 4 PASS + **Stage 25D** (`40` intervals, `157,481` `p ≡ 1 mod 24` primes, `0` missed on both wheels) | Orthogonal dual-wheel + Hardware ECC + Lean 4 audited |
| **Three-Way `10^20` (Stages 21/23/24)** | Local CPU `G_10(31, 47)` (`21.16 h`), local CPU `G_10(47, 71)` (`20.58 h`), and cloud NVIDIA L4 ECC `G_10(47, 71)` (`4.05 h`, `6.861×10^15 ints/s`, `5.23× / 5.08×` faster): three-way identical **`squares_skipped = 932,912,177`**, champion `93,111,194,519,588,931,841` (`min_e = 71`), **`14/14` counters & `20/20` Top-20 exact CPU↔L4 match**, `8,050,627/8,050,627` CPU witnesses Lean 4 PASS | Cross-architecture + dual-wheel + ECC closed |
| **6-Scale Titan Anatomy (Stage 25B)** | Across `10^10–10^21`, prime-`e` pure-QR stays **`80.0%–100.0%`** (`10^21` union Top 10: `92.5%/87.5%`) and composite-`e` CRT cross-blocking stays **`58.5%–75.0%`** (`10^21` union Top 10: `65.6% = 59/90`) | Arbitrary-precision `python-flint` verification |
| **Coppersmith/LLL vs. Dyachenko** | Anti-collapse window lifts `a=1` recovery `0/12 → 11/12` with sharp **`ρ = 1`** cliff (`9/10` vs `0/10`); Dyachenko ED2 quadric proved equivalent to Type II factorization (Lean `#76–#77`) | Theorem + FLINT LLL experiment (`n = 32`) |
| **Stages 26–28 Benchmarks** | `5.5M`-pair Kneser stabilizer census (`0` violations; `q=23` `12\|M` `#58` gives `8.19×` coverage gain); Dahan `J_min` across `858,581` primes (`10^3→10^20`) & **`126`** unique 6-scale titans (`10^14–10^21` dual-wheel union, `0` wild primes, `10^21` `max J = 5`); Bradford exact `S_1/S_2` extended to **`10^9`** (`1.871 → 2.368`) | Audited computation + exact sub-laws + empirical models |

### Cross-Platform Reproduction (Windows / Linux / macOS)

```bash
# 1. One-command quick check (stdlib-only Python 3: Lean source scan + sampling check up to 10^21 +
#    Lean checker build + all-declaration collectAxioms audit + built-in leanchecker kernel replay +
#    9,859/9,859 legacy certs + 69,860/69,860 prime-filter certs [auto-generated if uncached] +
#    negative/vacuous tamper tests + v2.0.2 data/Stage-26 receipt checks + 14/14 C+CUDA builds/self-tests)
python reproduce.py --quick

# 1b. Full Lean 4 Mathlib 4 verification (parallel CI job verify-lean4-mathlib):
#     builds erdos_straus_lemmas (85 thms) + StatementAudit (21 thms), runs Lean.collectAxioms
#     over 100% of declarations, and replays .olean files via built-in leanchecker
python reproduce.py --full-lean-only   # or add --full-lean to --quick

# 2. Verify full 522,782 surviving 10^19 prime witnesses (Release v1.1.0 asset, 13.66 MiB)
python reproduce.py --witnesses-archive witnesses_1e19_g9_m31_522782.tar.gz

# 3. Verify all 10^21 dual-wheel witness archives (Release v2.0.0 assets) & exhaustive 50M + 16k certificates
./lean4/verified_checker/.lake/build/bin/es_verified_checker --certs audit_all_wheels_50m_certs.tsv
./lean4/verified_checker/.lake/build/bin/es_verified_checker --certs audit_prime_filters_16000_certs.tsv
./lean4/verified_checker/.lake/build/bin/es_verified_checker --witnesses-dir <g10_47_71_dir> --max-n 1000000000000000000000
./lean4/verified_checker/.lake/build/bin/es_verified_checker --witnesses-dir <g10_31_47_dir> --max-n 1000000000000000000000

# 4. Run zero-code-sharing pure-Python/gmpy2 micro-interval audit across 40 windows in [10^20, 10^21]
#    (supports both .tsv.gz and plain .tsv extracted from Release archives)
python src/python/stage25d_independent_microslice_audit.py --wheels g10_47_71,g10_31_47 --workers 16
python src/python/stage25d_independent_microslice_audit.py --wheels g10_47_71,g10_31_47 \
  --certs-dir <certs_dir> --g10-47-71-dir <g10_47_71_dir> --g10-31-47-dir <g10_31_47_dir> --out <audit.json>

# 5. Build the zero-Mathlib Lean 4 native checker or the 85-theorem Mathlib 4 library + StatementAudit (requires elan)
cd lean4/verified_checker && lake build
cd lean4 && lake exe cache get && lake build

# 6. Cross-platform build of all 11 C engines & optional bilingual preprint rebuild
make -C src/c
make -C src/c stage18-trapv
pip install -r requirements.txt
python preprint/generate_figures.py
# Windows: .\preprint\build.ps1   |   Unix/macOS: make -C preprint pdf (EN) / make -C preprint pdf-zh (ZH)
```

### Trusted Computing Base (TCB)

1. **Hardware & wheel-orthogonality boundary**: Full `10^20` is closed three-way across x86-64 GCC (two orthogonal wheels) and cloud NVIDIA L4 Hardware ECC (CUDA PTX). Full `10^21` is closed across two orthogonal wheels (`G_10(47, 71)` and `G_10(31, 47)`) on Hardware-ECC NVIDIA L4 GPUs (`squares_skipped = 3,072,347,109`, `diff = 0`), plus `40` zero-code-sharing pure-Python/`gmpy2` micro-intervals (`157,481` `p ≡ 1 mod 24` primes, `0` missed on both wheels).
2. **Formal extraction boundary**: `es_verified_checker` formally closes all `1,422,570` composite-divisor certificates (`1,101` divisors `d <= 5×10^7` covering `G_8 → G_9 → G_10`), all `69,860` prime-filter certificates (`q <= 16,000`), and all surviving prime witnesses (`10^19`: `522,782`; `10^20` combined: `8,050,627`; `10^21` dual-wheel combined: `3,102,595`) inside Lean 4.36.0 `Kernel.lean` (guarded by `0 < d && rem < d`). A global completeness proof of the front-end C/CUDA sieve loops / wheel-lift indexing and the thin `Main.lean` I/O wrapper remain outside formal extraction.

### License & Citation

- **Code, Lean 4 proofs, and scripts**: [MIT License](LICENSE); **Preprint manuscripts & figures**: CC-BY 4.0 ([English PDF](preprint/erdos_straus_preprint.pdf) | [简体中文 PDF](preprint/erdos_straus_preprint_zh.pdf)).
- **Zenodo Permanent DOI**: Concept DOI (always resolves to latest version) [`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257). See also [`CITATION.cff`](CITATION.cff).

---

## 简体中文

围绕开放问题 **Erdős–Straus 猜想** 的系统性实验数学、形式化验证与计算数论研究仓库。该猜想断言：对任意整数 `n >= 2`，均存在正整数 `x, y, z` 满足

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}, \qquad n \ge 2,\quad x, y, z \in \mathbb{Z}_{>0}.
$$

**`v2.0.2`** 版本集成了 **Lean 4.36.0** 形式化验证（**`96/96`** 零 `sorry` 定理 + **`21/21`** 原始类型 `StatementAudit.lean`）、**`10^20` 三轮跨架构闭环**（本机 CPU + 云端 NVIDIA L4 硬件 ECC）、**正交双轮 `[2, 10^21]` 云端 NVIDIA L4 硬件 ECC 验证**（`G_10(47, 71)` 与 `G_10(31, 47)` 跳过平方数逐位全等为 **`3,072,347,109`**，合计 **`3,102,595/3,102,595`** 条见证、**`1,422,570/1,422,570`** 条覆盖 `G_8 → G_10` 全部 `1,101` 个约数 `d <= 5×10^7` 的合数证书、**`69,860/69,860`** 条素模滤网证书 `q <= 16,000` 全过 Lean 4 终审，另经 **Stage 25D** `40` 段零代码共享纯 Python/`gmpy2` 微区间抽检零漏筛）、**可追踪 V4 CUDA 引擎源码**（`src/cuda/stage24_l4_cuda_v4.cu`）、**六尺度（`10^10–10^21`）泰坦不变性**、**精确平移 Coppersmith/LLL 与 Dyachenko 仿射格对比**、**`5.5M` 对 Kneser 稳定子普查**、**Dahan 双分支免分解搜索深度 `J_min`（`10^3 → 10^21`）** 以及 **Bradford 精确 `S_1/S_2` 拓展至 `10^9`**。

### 核心里程碑（`v2.0.2`，Stages 1–28）

| 模块 | 核心结果 | 证据状态 |
| :--- | :--- | :--- |
| **Lean 4 形式化总库** | **`96 / 96`** 零 `sorry` 定理（`85` Mathlib 4 共 `15` 族 + `11` 带 `0 < d && rem < d` 防空真守卫的纯 `Init` 可执行定理）+ **`21/21`** 独立原始类型 `StatementAudit.lean` + 云端双 Job `Lean.collectAxioms` 全声明审计与内置 `leanchecker` `.olean` 内核重放 | 无条件机器内核证明（仅标准公理白名单） |
| **正交双轮 `[2, 10^21]` L4 ECC（Stage 25）** | 主轮 `G_10(47, 71)`（`26.92 GPU-h`，`1.032×10^16 ints/s`，`1,629,091` 求解）+ 正交轮 `G_10(31, 47)`（`24.12 GPU-h`，`1.152×10^16 ints/s`，`1,473,504` 求解）：**`squares_skipped = 3,072,347,109`（差值 `0`）**、**`0` 未解**；并集冠军 `804,131,519,032,507,436,521`（`min_e = 59`，Type II；主轮被 `d ∈ {13277, 92939}` 消除）；合计 **`3,102,595`** 见证、**`1,422,570`** 全轮 `50M` 证书（`1,101` 约数）与 **`69,860`** 素模证书 Lean 4 PASS + **Stage 25D** 双轮 `40` 微区间零漏筛 | 正交双轮 + 硬件 ECC + Lean 4 审计 |
| **三轮 `10^20` 跨架构（Stages 21/23/24）** | 本机 CPU `G_10(31, 47)`（`21.16 h`）、本机 CPU `G_10(47, 71)`（`20.58 h`）与云端 NVIDIA L4 ECC `G_10(47, 71)`（`4.05 h`，`6.861×10^15 ints/s`，提速 `5.23× / 5.08×`）：三轮 **`squares_skipped = 932,912,177`** 与冠军 `93,111,194,519,588,931,841`（`min_e = 71`）一致，**CPU↔L4 `14/14` 计数与 `20/20` Top 20 逐位全等**，`8,050,627/8,050,627` 本机见证 Lean 4 PASS | 跨架构 + 双轮正交 + ECC 闭环 |
| **六尺度泰坦解剖（Stage 25B）** | 横跨 `10^10–10^21`，素数 `e` 纯 QR 稳定占 **`80.0%–100.0%`**（`10^21` 并集 Top 10：`92.5%/87.5%`），合数 `e` CRT 跨模封锁占 **`58.5%–75.0%`**（`10^21` 并集 Top 10：`65.6% = 59/90`） | 任意精度 `python-flint` 核验 |
| **Coppersmith/LLL 与 Dyachenko 对比** | 反坍缩窗口下 `a=1` 恢复率 `0/12 → 11/12`、`ρ = 1` 悬崖 `9/10` vs `0/10`；Dyachenko ED2 二次曲面在 Lean `#76–#77` 中证毕等价于 Type II 分解 | 定理 + FLINT LLL 实证 |
| **Stages 26–28 前沿基准** | `5.5M` 对 Kneser 稳定子普查（`0` 违例，`q=23` `12\|M` 提升 `8.19×`）；Dahan `J_min` 实测 `858,581` 素数（`10^3→10^20`）与 **`126`** 个互异六尺度泰坦（`10^14–10^21` 双轮并集，`0` 野素数，`10^21` `max J = 5`）；Bradford 精确 `S_1/S_2` 推至 **`10^9`**（`1.871 → 2.368`） | 审计计算 + 精确子定律 + 启发式模型 |

### 许可与引用

- **代码、Lean 4 证明与脚本**：[MIT License](LICENSE)；**预印本手稿与图表**：CC-BY 4.0（[English PDF](preprint/erdos_straus_preprint.pdf) ｜ [简体中文 PDF](preprint/erdos_straus_preprint_zh.pdf)）。
- **Zenodo 永久 DOI**：Concept DOI（指向最新版本）[`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257)。另见 [`CITATION.cff`](CITATION.cff)。
