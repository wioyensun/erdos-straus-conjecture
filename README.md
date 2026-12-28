# 埃尔德什–施特劳斯猜想研究项目

[![Linux Reproducibility CI](https://github.com/wioyensun/erdos-straus-1e19/actions/workflows/reproduce.yml/badge.svg)](https://github.com/wioyensun/erdos-straus-1e19/actions/workflows/reproduce.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25713257.svg)](https://doi.org/10.5281/zenodo.25713257)

**作者**：严伟 (Wei Yan) · `wioyensun@gmail.com`  
**公开仓库**：<https://github.com/wioyensun/erdos-straus-1e19>

围绕开放问题 **Erdős–Straus 猜想**（$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$，$n \ge 2$）的系统性实验数学、**Lean 4.36.0** 形式化验证（**`58/58`** 定理）、**Coppersmith/LLL 相变分析**、**双轮异构 `10^19` 与流式 `G_10(31, 47)` 全量 `10^20` 验证及 Lean 4 原生审计**、**五尺度泰坦不变性**与 **QR 塌缩 / `5.5M` 对 `10^8→10^18` 双轨交叉实验** 独立研究仓库。

## 目录结构

```text
erdos-straus-1e19/
├── reproduce.py               # 跨平台一键复现验证入口（纯 Python 3 标准库，Windows / Linux / macOS）
├── requirements.txt           # 全部研究与分析脚本的 Python 依赖版本锁定
├── preprint/                  # 独立 A4 预印本交付物（v1.2.0，13 页 PDF、LaTeX、Bib、4 张矢量图、验证脚本、zip）
├── lean4/                     # 独立 Lean 4.36.0 工程：Mathlib 4 定理库（47/47）+ 零依赖原生校验器（11/11）
│   ├── lakefile.toml          # 锁定 Mathlib 4 v4.36.0
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lake-manifest.json     # 完整依赖哈希锁定
│   ├── erdos_straus_lemmas.lean
│   └── verified_checker/      # 零 Mathlib 纯 Init 可执行校验器（es_verified_checker，支持 --max-n）
├── src/
│   ├── c/                     # 跨平台 64/128 位多线程 C 筛（含 stage21 G_10/10^20、stage22 交叉）、es_compat.h 与 Makefile
│   └── python/                # 实验脚本、断点续跑编排器（run_1e20_campaign.py）、五尺度解剖与 es_paths.py
├── data/                      # 全部汇总 JSON / CSV / TSV（含 9,859 条合数证书与全阶段 1–22 输出）
├── reports/                   # 完整中文研究报告（Stages 1–22）
└── archive_runtime/           # 本地运行时归档（.bin 进度轮、.exe 可执行文件、分片日志、release_assets；.gitignore 排除）
```

## 核心里程碑（Stages 1–22）

| 模块 | 核心结果 | 证据状态 |
| :--- | :--- | :--- |
| **Lean 4 形式化总库** | **`58 / 58`** 零 `sorry` 定理（`47` Mathlib 4 + `11` 零 Mathlib 纯 `Init` 可执行 soundness 定理）：闭合模 24 素数归约、全部 `7/7` Salez 方程、Bradford `f(p)`、引擎不变式、2–3 QR 共谋与推广的 `<2, 3>` 子群 / `q ≡ 7 (mod 8)` 零加法规避定理 | 无条件机器内核证明（仅标准公理白名单） |
| **全量 `10^20` 验证（Stage 21）** | 流式 `G_10(31, 47)` + 64/128 位混合引擎扫完 `[2, 10^20]`（`200/200` 分片，`21.16 h`，`1.313×10^15 ints/s`，`0` 未解，**`3,825,584`** 素数中 **`3,094,080 > 2^64`**），全目录 Lean 4 原生校验 **`3,825,584/3,825,584 PASS`（`18.80 s`）** | 经 Lean 4 原生审计（单台非 ECC 主机 / 单轮） |
| **双轮全量 `10^19` 验证** | 异构进度轮 `G_9(47)` 与 `G_9(31)` 独立全量扫完 `[2, 10^19]`（`3.27 h` / `3.24 h`，`squares_skipped = 298,983,494` 逐位相等，`9,859/9,859` 合数无穷剩余类证书与 `522,782/522,782` 见证 Lean 4 原生 PASS） | 双轮异构 + Lean 4 审计（单台非 ECC 主机） |
| **五尺度泰坦不变性（Stage 21B）** | `10^20` 冠军 `p = 93,111,194,519,588,931,841`（`min_e = 71`, Type II）；`10^10–10^20` 五尺度上素数 `e` 纯 QR 稳定占 **`80.0%–92.6%`**，合数 `e` CRT 跨模封锁稳定占 **`58.5%–68.2%`**（`10^20` Top 9：`83.8%/81.1%` 与 `62.5%`） | 任意精度 `python-flint` 实证 |
| **Coppersmith/LLL 相变** | 揭示平凡短向量坍缩 `4cd(y+cp)-N = 4cdy-1`；反坍缩窗口下 `a=1` 恢复率 **`0/12 → 11/12`**，复现 **`ρ = 1`** 刀切相变悬崖（`9/10` vs `0/10`） | 定理 + FLINT LLL 实证（`n=32`） |
| **零参数 QR 与 `5.5M` 交叉（Stage 22）** | `C_q^{M24}/sqrt(ln M_q)` 拟合 `10^14` 达 **`0.9836–1.0407`**；16 核 C **`5,500,000`** 对 `10^8→10^18` 交叉（与 Stage 19 **`20/20`** 零误差一致，`#46` 命中 `389,465` 次 **`0`** 违例），`q = 23, 47, 71` 已全部快于纯 QR 衰减 | 精确子定律 + 条件启发式模型 |

## 跨平台一键复现（Windows / Linux / macOS）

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
# Windows: .\preprint\build.ps1   |   Unix/macOS: make -C preprint pdf
```

## 信任边界说明（TCB）

1. **硬件边界**：全量 `10^19`（双轮异构 `G_9(47)`/`G_9(31)`）与全量 `10^20`（单轮流式 `G_10(31, 47)`）均在单台非 ECC 消费级主机完成；严格消除硬件单比特静默错误仍需异地独立机器/ECC 主机复跑。
2. **前端筛逻辑边界**：`es_verified_checker` 已在 Lean 4 内核内闭合“合数无穷剩余类证书（`9,859` 条）+ 全量幸存素数见证（`10^19`: `522,782` 条 / `10^20`: `3,825,584` 条）”，但前端 C 筛循环覆盖性与 `is_square64/128()` 仍依赖源码审计。
3. **`10^20` 双轮复核**：`10^20` 尚未完成第二套异构模数进度轮（如 `G_10(47, 71)`）的逐位 `squares_skipped` 交叉核验。

## 许可与引用

- **代码、Lean 4 证明与脚本**：采用 [MIT License](LICENSE)；**预印本手稿与图表**：CC-BY 4.0。
- 本地 `archive_runtime/`（`.bin` 进度轮、`.exe`、分片日志）已通过 `.gitignore` 自动排除；仅靠 `src/c/build_g9_wheel.c` 本地即可重建 `.bin` 进度轮。
- **Zenodo 永久 DOI**：Concept DOI（指向最新版本）[`10.5281/zenodo.25713257`](https://doi.org/10.5281/zenodo.25713257) ｜ `v1.2.1` Version DOI [`10.5281/zenodo.25713258`](https://doi.org/10.5281/zenodo.25713258)（归档页：<https://zenodo.org/records/25713258>）。
