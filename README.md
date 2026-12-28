# Erdős–Straus Conjecture Research Project / 埃尔德什–施特劳斯猜想研究项目

[![Linux Reproducibility CI](https://github.com/wioyensun/erdos-straus-conjecture/actions/workflows/reproduce.yml/badge.svg)](https://github.com/wioyensun/erdos-straus-conjecture/actions/workflows/reproduce.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25713257.svg)](https://doi.org/10.5281/zenodo.25713257)

**[English](#english) | [简体中文](#简体中文)**

**Author / 作者**: Wei Yan (严伟) · `wioyensun@gmail.com`  
**Repository / 公开仓库**: <https://github.com/wioyensun/erdos-straus-conjecture>  
**Zenodo Concept DOI**: [`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257)

---

## English

An open experimental-mathematics, formal-verification, and computational-number-theory repository investigating the open **Erdős–Straus conjecture**, which asserts that for every integer `n >= 2` there exist positive integers `x, y, z` such that:

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}, \qquad n \ge 2,\quad x, y, z \in \mathbb{Z}_{>0}.
$$

This project integrates **Lean 4.36.0** formal verification (**`58/58`** zero-`sorry` theorems), **Coppersmith/LLL phase-transition analysis**, **heterogeneous double-checked `10^19` verification**, **streaming `G_10(31, 47)` full `10^20` verification with Lean 4 native witness auditing**, **5-scale titan QR/CRT invariance**, and **zero-parameter Landau–Ramanujan density / `5.5M`-pair `10^8 -> 10^18` two-track crossover experiments**.

### Repository Layout

```text
erdos-straus-conjecture/
├── reproduce.py               # Cross-platform one-command verifier (stdlib-only Python 3, Win/Linux/macOS)
├── requirements.txt           # Pinned Python dependencies for analysis, plotting, and preprint build
├── CITATION.cff               # CFF 1.2.0 citation metadata (linked to Zenodo Concept DOI)
├── .zenodo.json               # Automated CERN/Zenodo archival metadata
├── preprint/                  # Standalone A4 preprints (v1.2.0: 13-page EN & ZH PDFs, LaTeX, Bib, 4 vector figs, zip)
├── lean4/                     # Standalone Lean 4.36.0 project: Mathlib 4 (47/47) + pure-Init checker (11/11)
│   ├── lakefile.toml          # Locked to Mathlib 4 v4.36.0
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lake-manifest.json     # Full dependency hash lockfile
│   ├── erdos_straus_lemmas.lean
│   └── verified_checker/      # Zero-Mathlib pure-Init executable verifier (es_verified_checker, --max-n)
├── src/
│   ├── c/                     # Cross-platform 64/128-bit C sieves (stage21 G_10/10^20, stage22, stage23),
│   │                          # es_compat.h, and Makefile
│   └── python/                # Experiment scripts, resumable orchestrators (run_1e20_campaign.py,
│                              # run_1e20_doublecheck.py), 5-scale anatomy, and es_paths.py
├── data/                      # All aggregated JSON/CSV/TSV outputs (incl. 9,859 composite certs, Stages 1–23)
├── reports/                   # Complete Chinese research report (Stages 1–22)
└── archive_runtime/           # Local runtime cache (.bin wheels, .exe binaries, shard logs; .gitignore'd)
```

### Key Milestones (Stages 1–22)

| Pillar | Core Result | Epistemic Status |
| :--- | :--- | :--- |
| **Lean 4 Formalization** | **`58 / 58`** zero-`sorry` theorems (`47` Mathlib 4 + `11` zero-Mathlib pure-`Init` executable soundness theorems): closes mod-24 reduction, all `7/7` Salez equations, Bradford `f(p)`, engine invariants, `2`–`3` QR conspiracy, and generalized `<2, 3>`-subgroup / `q ≡ 7 (mod 8)` zero additive-avoidance theorems | Unconditional machine-checked proof (standard axiom whitelist only) |
| **Full `10^20` Verification (Stage 21)** | Streaming `G_10(31, 47)` + hybrid 64/128-bit engine scanned `[2, 10^20]` (`200/200` shards, `21.16 h`, `1.313×10^15 ints/s`, `0` unresolved, **`3,825,584`** primes with **`3,094,080 > 2^64`**); whole-directory Lean 4 native audit **`3,825,584 / 3,825,584 PASS` (`18.80 s`)** | Lean 4 natively audited (single non-ECC host / single wheel) |
| **Double-Checked `10^19` Verification** | Heterogeneous wheels `G_9(47)` and `G_9(31)` independently scanned `[2, 10^19]` (`3.27 h` / `3.24 h`, identical **`squares_skipped = 298,983,494`**, `9,859/9,859` infinite-class certs and `522,782/522,782` witnesses Lean 4 PASS) | Heterogeneous double-check + Lean 4 audited (single non-ECC host) |
| **5-Scale Titan Invariance (Stage 21B)** | `10^20` record survivor `p = 93,111,194,519,588,931,841` (`min_e = 71`, Type II); across `10^10–10^20`, prime `e` pure-QR stays **`80.0%–92.6%`** and composite `e` CRT cross-blocking stays **`58.5%–68.2%`** (`10^20` Top 9: `83.8%/81.1%` and `62.5%`) | Arbitrary-precision `python-flint` verification |
| **Coppersmith/LLL Phase Transition** | Identifies trivial short-vector collapse `4cd(y+cp)-N = 4cdy-1`; anti-collapse window lifts `a=1` recovery **`0/12 → 11/12`** and reproduces the sharp **`ρ = 1`** cliff (`9/10` vs `0/10`) | Theorem + FLINT LLL experiment (`n = 32`) |
| **Zero-Parameter QR & `5.5M` Crossover (Stage 22)** | `C_q^{M24}/sqrt(ln M_q)` fits `10^14` at **`0.9836–1.0407`**; 16-core C **`5,500,000`**-pair crossover across `10^8 → 10^18` (`20/20` zero mismatch vs Stage 19, `#46` hit `389,465` times with **`0`** violations); `q = 23, 47, 71` all decay faster in additive avoidance than pure-QR | Exact sub-laws + conditional heuristic model |

### Cross-Platform Reproduction (Windows / Linux / macOS)

```bash
# 1. One-command quick check (stdlib-only Python 3: sampling check + Lean native checker build +
#    9,859/9,859 infinite-class certs + negative tamper tests + C build with -ftrapv -Werror)
python reproduce.py --quick

# 2. Verify all 522,782 surviving 10^19 prime witnesses (Release v1.1.0 asset, 13.66 MiB)
#    SHA-256: db2edb2635095f4a15230f9b451338f68d22a75a0e963c5b3eb70a05569030ef
python reproduce.py --witnesses-archive witnesses_1e19_g9_m31_522782.tar.gz

# 3. Verify all 3,825,584 surviving 10^20 prime witnesses (Release v1.2.0 asset, 104.53 MiB)
#    SHA-256: f0f338e58d07b3d6dab847618a07b55ee96c6ff21a620948f337e5fb1d52e5e7
tar -xzf witnesses_1e20_g10_m31_47_3825584.tar.gz -C /tmp/es_wits_1e20
./lean4/verified_checker/.lake/build/bin/es_verified_checker --witnesses-dir /tmp/es_wits_1e20 --max-n 100000000000000000000

# 4. Build the zero-Mathlib Lean 4 native checker or the 47-theorem Mathlib 4 library (requires elan)
cd lean4/verified_checker && lake build
cd lean4 && lake exe cache get && lake build

# 5. Cross-platform build of all core C engines (Windows MinGW-w64 / Linux / macOS)
make -C src/c
make -C src/c stage18-trapv

# 6. Optional: install Python analysis deps, regenerate 4 vector figures, rebuild A4 preprint PDF
pip install -r requirements.txt
python preprint/generate_figures.py
# Windows: .\preprint\build.ps1   |   Unix/macOS: make -C preprint pdf (EN) / make -C preprint pdf-zh (ZH)
```

### Trusted Computing Base (TCB)

1. **Hardware boundary**: Both the full `10^19` double-check (`G_9(47)`/`G_9(31)`) and the `10^20` run (`G_10(31, 47)`) ran on a single consumer non-ECC host; eliminating silent single-bit hardware flips strictly requires an independent remote/ECC rerun.
2. **Front-end sieve boundary**: `es_verified_checker` formally closes the `9,859` composite infinite-class certificates and all surviving prime witnesses (`10^19`: `522,782`, `10^20`: `3,825,584`) inside the Lean 4 kernel, while C sieve-loop completeness and `is_square64/128()` still rely on source inspection.
3. **`10^20` heterogeneous double-check**: An orthogonal second-wheel run (`G_10(47, 71)` via `src/c/stage23_g10_doublecheck_engine.c`) for bit-for-bit `squares_skipped = 932,912,177` cross-verification is not yet complete (engine implemented and in campaign).

### License & Citation

- **Code, Lean 4 proofs, and scripts**: [MIT License](LICENSE); **Preprint manuscripts & figures**: CC-BY 4.0 ([English PDF (13 pp.)](preprint/erdos_straus_preprint.pdf) | [简体中文 PDF (13 pp.)](preprint/erdos_straus_preprint_zh.pdf)).
- Local `archive_runtime/` (`.bin` wheels, `.exe` binaries, shard logs) is excluded via `.gitignore`; `.bin` wheels can be rebuilt locally from `src/c/build_g9_wheel.c`.
- **Zenodo Permanent DOI**: Concept DOI (always resolves to latest version) [`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257) | `v1.2.1` Version DOI [`10.5281/zenodo.25713258`](https://doi.org/10.5281/zenodo.25713258) (record: <https://zenodo.org/records/25713258>). See also [`CITATION.cff`](CITATION.cff).

---

## 简体中文

围绕开放问题 **Erdős–Straus 猜想** 的系统性实验数学、形式化验证与计算数论研究仓库。该猜想断言：对任意整数 `n >= 2`，均存在正整数 `x, y, z` 满足

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}, \qquad n \ge 2,\quad x, y, z \in \mathbb{Z}_{>0}.
$$

本项目涵盖 **Lean 4.36.0** 形式化验证（**`58/58`** 零 `sorry` 定理）、**Coppersmith/LLL 相变分析**、**双轮异构 `10^19` 与流式 `G_10(31, 47)` 全量 `10^20` 验证及 Lean 4 原生审计**、**五尺度泰坦不变性**与 **QR 塌缩 / `5.5M` 对 `10^8→10^18` 双轨交叉实验**。

### 目录结构

```text
erdos-straus-conjecture/
├── reproduce.py               # 跨平台一键复现验证入口（纯 Python 3 标准库，Windows / Linux / macOS）
├── requirements.txt           # 全部研究与分析脚本的 Python 依赖版本锁定
├── CITATION.cff               # CFF 1.2.0 引用元数据（已挂接 Zenodo Concept DOI）
├── .zenodo.json               # CERN/Zenodo 自动归档元数据
├── preprint/                  # 独立 A4 预印本交付物（v1.2.0：13 页英文版 & 13 页简体中文版 PDF、LaTeX、Bib、4 张矢量图、zip）
├── lean4/                     # 独立 Lean 4.36.0 工程：Mathlib 4 定理库（47/47）+ 零依赖原生校验器（11/11）
│   ├── lakefile.toml          # 锁定 Mathlib 4 v4.36.0
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lake-manifest.json     # 完整依赖哈希锁定
│   ├── erdos_straus_lemmas.lean
│   └── verified_checker/      # 零 Mathlib 纯 Init 可执行校验器（es_verified_checker，支持 --max-n）
├── src/
│   ├── c/                     # 跨平台 64/128 位多线程 C 筛（含 stage21 G_10/10^20、stage22 交叉、stage23 双轮复核）、
│   │                          # es_compat.h 与 Makefile
│   └── python/                # 实验脚本、断点续跑编排器（run_1e20_campaign.py / run_1e20_doublecheck.py）、
│                              # 五尺度解剖与 es_paths.py
├── data/                      # 全部汇总 JSON / CSV / TSV（含 9,859 条合数证书与全阶段 1–23 输出）
├── reports/                   # 完整中文研究报告（Stages 1–22）
└── archive_runtime/           # 本地运行时归档（.bin 进度轮、.exe 可执行文件、分片日志、release_assets；.gitignore 排除）
```

### 核心里程碑（Stages 1–22）

| 模块 | 核心结果 | 证据状态 |
| :--- | :--- | :--- |
| **Lean 4 形式化总库** | **`58 / 58`** 零 `sorry` 定理（`47` Mathlib 4 + `11` 零 Mathlib 纯 `Init` 可执行 soundness 定理）：闭合模 24 素数归约、全部 `7/7` Salez 方程、Bradford `f(p)`、引擎不变式、2–3 QR 共谋与推广的 `<2, 3>` 子群 / `q ≡ 7 (mod 8)` 零加法规避定理 | 无条件机器内核证明（仅标准公理白名单） |
| **全量 `10^20` 验证（Stage 21）** | 流式 `G_10(31, 47)` + 64/128 位混合引擎扫完 `[2, 10^20]`（`200/200` 分片，`21.16 h`，`1.313×10^15 ints/s`，`0` 未解，**`3,825,584`** 素数中 **`3,094,080 > 2^64`**），全目录 Lean 4 原生校验 **`3,825,584/3,825,584 PASS`（`18.80 s`）** | 经 Lean 4 原生审计（单台非 ECC 主机 / 单轮） |
| **双轮全量 `10^19` 验证** | 异构进度轮 `G_9(47)` 与 `G_9(31)` 独立全量扫完 `[2, 10^19]`（`3.27 h` / `3.24 h`，`squares_skipped = 298,983,494` 逐位相等，`9,859/9,859` 合数无穷剩余类证书与 `522,782/522,782` 见证 Lean 4 原生 PASS） | 双轮异构 + Lean 4 审计（单台非 ECC 主机） |
| **五尺度泰坦不变性（Stage 21B）** | `10^20` 冠军 `p = 93,111,194,519,588,931,841`（`min_e = 71`, Type II）；`10^10–10^20` 五尺度上素数 `e` 纯 QR 稳定占 **`80.0%–92.6%`**，合数 `e` CRT 跨模封锁稳定占 **`58.5%–68.2%`**（`10^20` Top 9：`83.8%/81.1%` 与 `62.5%`） | 任意精度 `python-flint` 实证 |
| **Coppersmith/LLL 相变** | 揭示平凡短向量坍缩 `4cd(y+cp)-N = 4cdy-1`；反坍缩窗口下 `a=1` 恢复率 **`0/12 → 11/12`**，复现 **`ρ = 1`** 刀切相变悬崖（`9/10` vs `0/10`） | 定理 + FLINT LLL 实证（`n=32`） |
| **零参数 QR 与 `5.5M` 交叉（Stage 22）** | `C_q^{M24}/sqrt(ln M_q)` 拟合 `10^14` 达 **`0.9836–1.0407`**；16 核 C **`5,500,000`** 对 `10^8→10^18` 交叉（与 Stage 19 **`20/20`** 零误差一致，`#46` 命中 `389,465` 次 **`0`** 违例），`q = 23, 47, 71` 已全部快于纯 QR 衰减 | 精确子定律 + 条件启发式模型 |

### 跨平台一键复现（Windows / Linux / macOS）

```bash
# 1. 一键复现核验（纯 Python 3 标准库，自动执行：抽样验证 + Lean 原生校验器编译 +
#    9,859/9,859 无穷剩余类证书 + 负例篡改测试 + 跨平台 C 编译检查（含 -ftrapv -Werror））
python reproduce.py --quick

# 2. 复核全量 522,782 条 10^19 幸存素数见证（Release v1.1.0 资产，13.66 MiB）
#    SHA-256: db2edb2635095f4a15230f9b451338f68d22a75a0e963c5b3eb70a05569030ef
python reproduce.py --witnesses-archive witnesses_1e19_g9_m31_522782.tar.gz

# 3. 复核全量 3,825,584 条 10^20 幸存素数见证（Release v1.2.0 资产，104.53 MiB）
#    SHA-256: f0f338e58d07b3d6dab847618a07b55ee96c6ff21a620948f337e5fb1d52e5e7
tar -xzf witnesses_1e20_g10_m31_47_3825584.tar.gz -C /tmp/es_wits_1e20
./lean4/verified_checker/.lake/build/bin/es_verified_checker --witnesses-dir /tmp/es_wits_1e20 --max-n 100000000000000000000

# 4. 单独构建与运行零 Mathlib 的 Lean 4 原生校验器 / 47 条 Mathlib 定理库（需安装 elan）
cd lean4/verified_checker && lake build
cd lean4 && lake exe cache get && lake build

# 5. 跨平台编译全部核心 C 引擎（Windows MinGW-w64 / Linux / macOS）
make -C src/c
make -C src/c stage18-trapv

# 6. 可选：安装 Python 分析依赖、重绘 4 张矢量图、重编译 A4 预印本 PDF
pip install -r requirements.txt
python preprint/generate_figures.py
# Windows: .\preprint\build.ps1   |   Unix/macOS: make -C preprint pdf (EN) / make -C preprint pdf-zh (ZH)
```

### 信任边界说明（TCB）

1. **硬件边界**：全量 `10^19`（双轮异构 `G_9(47)`/`G_9(31)`）与全量 `10^20`（单轮流式 `G_10(31, 47)`）均在单台非 ECC 消费级主机完成；严格消除硬件单比特静默错误仍需异地独立机器/ECC 主机复跑。
2. **前端筛逻辑边界**：`es_verified_checker` 已在 Lean 4 内核内闭合“合数无穷剩余类证书（`9,859` 条）+ 全量幸存素数见证（`10^19`: `522,782` 条 / `10^20`: `3,825,584` 条）”，但前端 C 筛循环覆盖性与 `is_square64/128()` 仍依赖源码审计。
3. **`10^20` 双轮复核**：`10^20` 尚未完成第二套异构模数进度轮（`G_10(47, 71)`，对应 `src/c/stage23_g10_doublecheck_engine.c`）的逐位 `squares_skipped = 932,912,177` 交叉核验（引擎已构建并正在执行中）。

### 许可与引用

- **代码、Lean 4 证明与脚本**：采用 [MIT License](LICENSE)；**预印本手稿与图表**：CC-BY 4.0（[English PDF (13 pp.)](preprint/erdos_straus_preprint.pdf) ｜ [简体中文 PDF（13 页）](preprint/erdos_straus_preprint_zh.pdf)）。
- 本地 `archive_runtime/`（`.bin` 进度轮、`.exe`、分片日志）已通过 `.gitignore` 自动排除；仅靠 `src/c/build_g9_wheel.c` 本地即可重建 `.bin` 进度轮。
- **Zenodo 永久 DOI**：Concept DOI（指向最新版本）[`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257) ｜ `v1.2.1` Version DOI [`10.5281/zenodo.25713258`](https://doi.org/10.5281/zenodo.25713258)（归档页：<https://zenodo.org/records/25713258>）。另见 [`CITATION.cff`](CITATION.cff)。
