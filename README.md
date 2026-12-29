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

This project integrates **Lean 4.36.0** formal verification (**`67/67`** zero-`sorry` theorems + standalone raw-type `StatementAudit.lean`), **Coppersmith/LLL phase-transition analysis**, **heterogeneous double-checked `10^19` and `10^20` verification** with **Lean 4 native witness & all-wheels composite-certificate auditing (`206,233/206,233`)**, **5-scale titan QR/CRT invariance**, and **zero-parameter Landau–Ramanujan density / `5.5M`-pair `10^8 -> 10^18` two-track crossover experiments**.

### Repository Layout

```text
erdos-straus-conjecture/
├── reproduce.py               # Cross-platform one-command verifier (stdlib-only Python 3, Win/Linux/macOS)
├── requirements.txt           # Pinned Python dependencies for analysis, plotting, and preprint build
├── CITATION.cff               # CFF 1.3.0 citation metadata (linked to Zenodo Concept DOI)
├── .zenodo.json               # Automated CERN/Zenodo archival metadata
├── preprint/                  # Standalone A4 preprints (v1.3.0: EN & ZH PDFs, LaTeX, Bib, 4 vector figs; bundle zip on Releases)
├── lean4/                     # Standalone Lean 4.36.0 project: Mathlib 4 (56/56), StatementAudit.lean (10 thms),
│                              # and pure-Init checker (11/11, guarded by 0 < d && rem < d)
│   ├── lakefile.toml          # Locked to Mathlib 4 v4.36.0
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lake-manifest.json     # Full dependency hash lockfile
│   ├── erdos_straus_lemmas.lean
│   ├── StatementAudit.lean    # Standalone raw-type audit restating 10 flagship theorems
│   └── verified_checker/      # Zero-Mathlib pure-Init executable verifier (es_verified_checker, --max-n)
├── src/
│   ├── c/                     # Cross-platform 64/128-bit C sieves (stage21, stage22, stage23 Barrett + threads),
│   │                          # audit_composite_kills.c (--all-wheels), es_compat.h, and Makefile
│   └── python/                # Experiment scripts, resumable orchestrators (run_1e20_campaign.py,
│                              # run_1e20_doublecheck.py), 5-scale anatomy, and es_paths.py
├── data/                      # All aggregated JSON/CSV/TSV outputs (Stages 1–23, all-wheels audit JSON)
└── archive_runtime/           # Local runtime cache (.bin wheels, .exe binaries, shard logs; .gitignore'd)
```

### Key Milestones (Stages 1–23)

| Pillar | Core Result | Epistemic Status |
| :--- | :--- | :--- |
| **Lean 4 Formalization** | **`67 / 67`** zero-`sorry` theorems (`56` Mathlib 4 across 12 families incl. Mordell-24, all `7/7` Salez equations, Bradford `f(p)`, `2`–`3` QR conspiracy, generalized `<2, 3>`-subgroup, and Dahan (2026) involution & dual two-parameter iff criteria + `11` guarded pure-`Init` executable soundness theorems with `0 < d && rem < d` anti-vacuity checks) + standalone 10-theorem raw-type `StatementAudit.lean` | Unconditional machine-checked proof (standard axiom whitelist only) |
| **Double-Checked `10^20` Verification (Stages 21 & 23)** | Orthogonal streaming wheels `G_10(31, 47)` (`21.16 h`, `1.313×10^15 ints/s`, `3,825,584` primes) and Barrett-accelerated `G_10(47, 71)` (`20.58 h`, `1.350×10^15 ints/s`, `4,225,043` primes) both scanned `[2, 10^20]`: **bit-for-bit identical `squares_skipped = 932,912,177`**, `0` unresolved, identical champion `93,111,194,519,588,931,841` (`min_e = 71`), `18/20` Top-20 overlap, **`8,050,627/8,050,627` combined witnesses** and **`206,233/206,233` all-wheels composite certs (`416` divisors `d <= 10^6`)** Lean 4 PASS | Heterogeneous dual-wheel + Lean 4 audited (single non-ECC host) |
| **Double-Checked `10^19` Verification** | Heterogeneous wheels `G_9(47)` and `G_9(31)` independently scanned `[2, 10^19]` (`3.27 h` / `3.24 h`, identical **`squares_skipped = 298,983,494`**, `9,859/9,859` legacy certs and `522,782/522,782` witnesses Lean 4 PASS) | Heterogeneous double-check + Lean 4 audited (single non-ECC host) |
| **5-Scale Titan Invariance (Stage 21B)** | `10^20` record survivor `p = 93,111,194,519,588,931,841` (`min_e = 71`, Type II); across `10^10–10^20`, prime `e` pure-QR stays **`80.0%–92.6%`** and composite `e` CRT cross-blocking stays **`58.5%–68.2%`** (`10^20` Top 9: `83.8%/81.1%` and `62.5%`) | Arbitrary-precision `python-flint` verification |
| **Coppersmith/LLL Phase Transition** | Identifies trivial short-vector collapse `4cd(y+cp)-N = 4cdy-1`; anti-collapse window lifts `a=1` recovery **`0/12 → 11/12`** and reproduces the sharp **`ρ = 1`** cliff (`9/10` vs `0/10`) | Theorem + FLINT LLL experiment (`n = 32`) |
| **Zero-Parameter QR & `5.5M` Crossover (Stage 22)** | `C_q^{M24}/sqrt(ln M_q)` fits `10^14` at **`0.9836–1.0407`**; 16-core C **`5,500,000`**-pair crossover across `10^8 → 10^18` (`20/20` zero mismatch vs Stage 19, `#46` hit `389,465` times with **`0`** violations); `q = 23, 47, 71` all decay faster in additive avoidance than pure-QR | Exact sub-laws + conditional heuristic model |

### Cross-Platform Reproduction (Windows / Linux / macOS)

```bash
# 1. One-command quick check (stdlib-only Python 3: sampling check + Lean native checker build +
#    9,859/9,859 infinite-class certs + negative/vacuous tamper tests + 7 C builds incl. -ftrapv -Werror)
python reproduce.py --quick

# 2. Verify all 522,782 surviving 10^19 prime witnesses (Release v1.1.0 asset, 13.66 MiB)
#    SHA-256: db2edb2635095f4a15230f9b451338f68d22a75a0e963c5b3eb70a05569030ef
python reproduce.py --witnesses-archive witnesses_1e19_g9_m31_522782.tar.gz

# 3. Verify all 3,825,584 Stage 21 (G_10(31,47)) 10^20 witnesses (Release v1.2.0 asset, 104.53 MiB)
#    SHA-256: f0f338e58d07b3d6dab847618a07b55ee96c6ff21a620948f337e5fb1d52e5e7
tar -xzf witnesses_1e20_g10_m31_47_3825584.tar.gz -C /tmp/es_wits_1e20_s21
./lean4/verified_checker/.lake/build/bin/es_verified_checker --witnesses-dir /tmp/es_wits_1e20_s21 --max-n 100000000000000000000

# 4. Verify all 4,225,043 Stage 23 (G_10(47,71)) 10^20 witnesses (Release v1.3.0 asset, 115.45 MiB)
#    SHA-256: 42490c0d7c5adf5808325e64a29d9386abf822c34f687fc124b18eb05c3b9b85
tar -xzf witnesses_1e20_g10_m47_71_4225043.tar.gz -C /tmp/es_wits_1e20_s23
./lean4/verified_checker/.lake/build/bin/es_verified_checker --witnesses-dir /tmp/es_wits_1e20_s23 --max-n 100000000000000000000

# 5. Verify all 206,233 all-wheels composite certificates (416 divisors d <= 10^6, Release v1.3.0, 1.91 MiB)
#    SHA-256: e161387dd5213804d332bbbd3a4479f33f7f2a31417d09b56396402bd01e318b
tar -xzf certs_all_wheels_1m_416d_206233.tar.gz -C /tmp/es_certs_1m
./lean4/verified_checker/.lake/build/bin/es_verified_checker --certs /tmp/es_certs_1m/audit_all_wheels_1m_certs.tsv

# 6. Build the zero-Mathlib Lean 4 native checker or the 56-theorem Mathlib 4 library + StatementAudit (requires elan)
cd lean4/verified_checker && lake build
cd lean4 && lake exe cache get && lake build

# 7. Cross-platform build of all core C engines & optional bilingual preprint rebuild
make -C src/c
make -C src/c stage18-trapv
pip install -r requirements.txt
python preprint/generate_figures.py
# Windows: .\preprint\build.ps1   |   Unix/macOS: make -C preprint pdf (EN) / make -C preprint pdf-zh (ZH)
```

### Trusted Computing Base (TCB)

1. **Hardware boundary**: Both the full `10^19` double-check (`G_9(47)`/`G_9(31)`) and the full `10^20` double-check (`G_10(31, 47)`/`G_10(47, 71)`) ran on a single consumer non-ECC host; eliminating silent single-bit hardware flips strictly requires an independent remote/ECC cross-architecture rerun.
2. **Front-end sieve boundary**: `es_verified_checker` formally closes all `206,233` composite infinite-class certificates (`416` divisors `d <= 10^6`, guarded by `0 < d && rem < d`) and all surviving prime witnesses (`10^19`: `522,782`; `10^20` combined: `8,050,627`) inside the Lean 4 kernel, while C sieve-loop completeness, `is_square64/128()`, and the thin `Main.lean` string-parsing I/O wrapper remain outside formal extraction.

### License & Citation

- **Code, Lean 4 proofs, and scripts**: [MIT License](LICENSE); **Preprint manuscripts & figures**: CC-BY 4.0 ([English PDF](preprint/erdos_straus_preprint.pdf) | [简体中文 PDF](preprint/erdos_straus_preprint_zh.pdf)).
- Local `archive_runtime/` (`.bin` wheels, `.exe` binaries, shard logs) is excluded via `.gitignore`; `.bin` wheels can be rebuilt locally from `src/c/build_g9_wheel.c`.
- **Zenodo Permanent DOI**: Concept DOI (always resolves to latest version) [`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257) | `v1.2.1` Version DOI [`10.5281/zenodo.25713258`](https://doi.org/10.5281/zenodo.25713258) (record: <https://zenodo.org/records/25713258>). See also [`CITATION.cff`](CITATION.cff).

---

## 简体中文

围绕开放问题 **Erdős–Straus 猜想** 的系统性实验数学、形式化验证与计算数论研究仓库。该猜想断言：对任意整数 `n >= 2`，均存在正整数 `x, y, z` 满足

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}, \qquad n \ge 2,\quad x, y, z \in \mathbb{Z}_{>0}.
$$

本项目涵盖 **Lean 4.36.0** 形式化验证（**`67/67`** 零 `sorry` 定理 + 独立原始类型审计入口 `StatementAudit.lean`）、**Coppersmith/LLL 相变分析**、**双轮异构 `10^19` 与双轮正交 `G_10(31, 47)` / `G_10(47, 71)` 全量 `10^20` 验证及 Lean 4 原生审计（含全四轮 `206,233/206,233` 条合数证书）**、**五尺度泰坦不变性**与 **QR 塌缩 / `5.5M` 对 `10^8→10^18` 双轨交叉实验**。

### 目录结构

```text
erdos-straus-conjecture/
├── reproduce.py               # 跨平台一键复现验证入口（纯 Python 3 标准库，Windows / Linux / macOS）
├── requirements.txt           # 全部研究与分析脚本的 Python 依赖版本锁定
├── CITATION.cff               # CFF 1.3.0 引用元数据（已挂接 Zenodo Concept DOI）
├── .zenodo.json               # CERN/Zenodo 自动归档元数据
├── preprint/                  # 独立 A4 预印本交付物（v1.3.0：英文版 & 简体中文版 PDF、LaTeX、Bib、4 张矢量图；单包 zip 见 Releases）
├── lean4/                     # 独立 Lean 4.36.0 工程：Mathlib 4（56/56）、StatementAudit.lean（10 条）
│                              # 与零依赖纯 Init 校验器（11/11，含 0 < d && rem < d 防空真守卫）
│   ├── lakefile.toml          # 锁定 Mathlib 4 v4.36.0
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lake-manifest.json     # 完整依赖哈希锁定
│   ├── erdos_straus_lemmas.lean
│   ├── StatementAudit.lean    # 独立原始类型审计总表（10 条核心主定理）
│   └── verified_checker/      # 零 Mathlib 纯 Init 可执行校验器（es_verified_checker，支持 --max-n）
├── src/
│   ├── c/                     # 跨平台 64/128 位多线程 C 筛（stage21、stage22、stage23 Barrett+线程参数）、
│   │                          # audit_composite_kills.c（--all-wheels）、es_compat.h 与 Makefile
│   └── python/                # 实验脚本、断点续跑编排器（run_1e20_campaign.py / run_1e20_doublecheck.py）、
│                              # 五尺度解剖与 es_paths.py
├── data/                      # 全部汇总 JSON / CSV / TSV（全阶段 1–23 输出与全四轮证书审计 JSON）
└── archive_runtime/           # 本地运行时归档（.bin 进度轮、.exe 可执行文件、分片日志、release_assets；.gitignore 排除）
```

### 核心里程碑（Stages 1–23）

| 模块 | 核心结果 | 证据状态 |
| :--- | :--- | :--- |
| **Lean 4 形式化总库** | **`67 / 67`** 零 `sorry` 定理（`56` Mathlib 4 共 12 族：Mordell-24、全部 `7/7` Salez 方程、Bradford `f(p)`、2–3 QR 共谋、推广 `<2, 3>` 子群与 Dahan (2026) 对合及双参数充要判据 + `11` 带 `0 < d && rem < d` 防空真守卫的纯 `Init` 可执行 soundness 定理）+ 独立 10 条原始类型 `StatementAudit.lean` | 无条件机器内核证明（仅标准公理白名单） |
| **双轮全量 `10^20` 验证（Stages 21 & 23）** | 正交流式轮 `G_10(31, 47)`（`21.16 h`，`1.313×10^15 ints/s`，`3,825,584` 素数）与 Barrett 加速轮 `G_10(47, 71)`（`20.58 h`，`1.350×10^15 ints/s`，`4,225,043` 素数）独立扫完 `[2, 10^20]`：**`squares_skipped = 932,912,177` 逐位完全相等**，`0` 未解，冠军同为 `93,111,194,519,588,931,841`（`min_e = 71`），Top 20 重合 `18/20`；合计 **`8,050,627/8,050,627` 见证**与 **`206,233/206,233` 全四轮合数证书（`416` 约数 `d <= 10^6`）** Lean 4 PASS | 双轮异构 + Lean 4 原生审计（单台非 ECC 主机） |
| **双轮全量 `10^19` 验证** | 异构进度轮 `G_9(47)` 与 `G_9(31)` 独立全量扫完 `[2, 10^19]`（`3.27 h` / `3.24 h`，`squares_skipped = 298,983,494` 逐位相等，`9,859/9,859` 历史合数证书与 `522,782/522,782` 见证 Lean 4 原生 PASS） | 双轮异构 + Lean 4 审计（单台非 ECC 主机） |
| **五尺度泰坦不变性（Stage 21B）** | `10^20` 冠军 `p = 93,111,194,519,588,931,841`（`min_e = 71`, Type II）；`10^10–10^20` 五尺度上素数 `e` 纯 QR 稳定占 **`80.0%–92.6%`**，合数 `e` CRT 跨模封锁稳定占 **`58.5%–68.2%`**（`10^20` Top 9：`83.8%/81.1%` 与 `62.5%`） | 任意精度 `python-flint` 实证 |
| **Coppersmith/LLL 相变** | 揭示平凡短向量坍缩 `4cd(y+cp)-N = 4cdy-1`；反坍缩窗口下 `a=1` 恢复率 **`0/12 → 11/12`**，复现 **`ρ = 1`** 刀切相变悬崖（`9/10` vs `0/10`） | 定理 + FLINT LLL 实证（`n=32`） |
| **零参数 QR 与 `5.5M` 交叉（Stage 22）** | `C_q^{M24}/sqrt(ln M_q)` 拟合 `10^14` 达 **`0.9836–1.0407`**；16 核 C **`5,500,000`** 对 `10^8→10^18` 交叉（与 Stage 19 **`20/20`** 零误差一致，`#46` 命中 `389,465` 次 **`0`** 违例），`q = 23, 47, 71` 已全部快于纯 QR 衰减 | 精确子定律 + 条件启发式模型 |

### 跨平台一键复现（Windows / Linux / macOS）

```bash
# 1. 一键复现核验（纯 Python 3 标准库：抽样验证 + Lean 原生校验器编译 +
#    9,859/9,859 无穷剩余类证书 + 负例/空真篡改测试 + 7 项跨平台 C 编译检查（含 -ftrapv -Werror））
python reproduce.py --quick

# 2. 复核全量 522,782 条 10^19 幸存素数见证（Release v1.1.0 资产，13.66 MiB）
#    SHA-256: db2edb2635095f4a15230f9b451338f68d22a75a0e963c5b3eb70a05569030ef
python reproduce.py --witnesses-archive witnesses_1e19_g9_m31_522782.tar.gz

# 3. 复核 Stage 21 (G_10(31,47)) 3,825,584 条 10^20 见证（Release v1.2.0 资产，104.53 MiB）
#    SHA-256: f0f338e58d07b3d6dab847618a07b55ee96c6ff21a620948f337e5fb1d52e5e7
tar -xzf witnesses_1e20_g10_m31_47_3825584.tar.gz -C /tmp/es_wits_1e20_s21
./lean4/verified_checker/.lake/build/bin/es_verified_checker --witnesses-dir /tmp/es_wits_1e20_s21 --max-n 100000000000000000000

# 4. 复核 Stage 23 (G_10(47,71)) 4,225,043 条 10^20 见证（Release v1.3.0 资产，115.45 MiB）
#    SHA-256: 42490c0d7c5adf5808325e64a29d9386abf822c34f687fc124b18eb05c3b9b85
tar -xzf witnesses_1e20_g10_m47_71_4225043.tar.gz -C /tmp/es_wits_1e20_s23
./lean4/verified_checker/.lake/build/bin/es_verified_checker --witnesses-dir /tmp/es_wits_1e20_s23 --max-n 100000000000000000000

# 5. 复核全四轮 206,233 条合数证书（416 个约数 d <= 10^6，Release v1.3.0 资产，1.91 MiB）
#    SHA-256: e161387dd5213804d332bbbd3a4479f33f7f2a31417d09b56396402bd01e318b
tar -xzf certs_all_wheels_1m_416d_206233.tar.gz -C /tmp/es_certs_1m
./lean4/verified_checker/.lake/build/bin/es_verified_checker --certs /tmp/es_certs_1m/audit_all_wheels_1m_certs.tsv

# 6. 单独构建与运行零 Mathlib 的 Lean 4 原生校验器 / 56 条 Mathlib 定理库与 StatementAudit（需安装 elan）
cd lean4/verified_checker && lake build
cd lean4 && lake exe cache get && lake build

# 7. 跨平台编译全部核心 C 引擎与双语预印本重编译
make -C src/c
make -C src/c stage18-trapv
pip install -r requirements.txt
python preprint/generate_figures.py
# Windows: .\preprint\build.ps1   |   Unix/macOS: make -C preprint pdf (EN) / make -C preprint pdf-zh (ZH)
```

### 信任边界说明（TCB）

1. **硬件边界**：全量 `10^19`（双轮异构 `G_9(47)`/`G_9(31)`）与全量 `10^20`（双轮正交 `G_10(31, 47)`/`G_10(47, 71)`）均在同一台非 ECC 消费级主机完成；严格消除硬件单比特静默翻转仍需异地独立 ECC 跨架构复跑。
2. **前端筛逻辑边界**：`es_verified_checker` 已在 Lean 4 内核内闭合“全四轮合数无穷剩余类证书（`206,233` 条，`416` 个约数 `d <= 10^6`，含 `0 < d && rem < d` 防空真守卫）+ 全量幸存素数见证（`10^19`: `522,782` 条 / `10^20` 两轮合计: `8,050,627` 条）”，但前端 C 筛循环覆盖性、`is_square64/128()` 与薄层 `Main.lean` 字符串解析 I/O 包装仍位于形式化提取之外。

### 许可与引用

- **代码、Lean 4 证明与脚本**：采用 [MIT License](LICENSE)；**预印本手稿与图表**：CC-BY 4.0（[English PDF](preprint/erdos_straus_preprint.pdf) ｜ [简体中文 PDF](preprint/erdos_straus_preprint_zh.pdf)）。
- 本地 `archive_runtime/`（`.bin` 进度轮、`.exe`、分片日志）已通过 `.gitignore` 自动排除；仅靠 `src/c/build_g9_wheel.c` 本地即可重建 `.bin` 进度轮。
- **Zenodo 永久 DOI**：Concept DOI（指向最新版本）[`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257) ｜ `v1.2.1` Version DOI [`10.5281/zenodo.25713258`](https://doi.org/10.5281/zenodo.25713258)（归档页：<https://zenodo.org/records/25713258>）。另见 [`CITATION.cff`](CITATION.cff)。
