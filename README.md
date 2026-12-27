# 埃尔德什–施特劳斯猜想研究项目

[![Linux Reproducibility CI](https://github.com/wioyensun/erdos-straus-1e19/actions/workflows/reproduce.yml/badge.svg)](https://github.com/wioyensun/erdos-straus-1e19/actions/workflows/reproduce.yml)

**作者**：严伟 (Wei Yan) · `wioyensun@gmail.com`  
**公开仓库**：<https://github.com/wioyensun/erdos-straus-1e19>

围绕开放问题 **Erdős–Straus 猜想**（$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$，$n \ge 2$）的系统性实验数学、**Lean 4.36.0** 形式化验证、**Coppersmith/LLL 相变分析**、**双轮异构 `10^19` 全量验证与审计**及 **QR 塌缩 / 双轨加法规避解析模型** 独立研究仓库。

## 目录结构

```text
erdos-straus-1e19/
├── reproduce.py               # 跨平台一键复现验证入口（纯 Python 3 标准库，Windows / Linux / macOS）
├── requirements.txt           # 全部研究与分析脚本的 Python 依赖版本锁定
├── preprint/                  # 独立 A4 预印本交付物（v1.1.0，12 页 PDF、LaTeX、Bib、4 张矢量图、验证脚本、zip）
├── lean4/                     # 独立 Lean 4.36.0 工程：Mathlib 4 定理库（43/43）+ 零依赖原生校验器（11/11）
│   ├── lakefile.toml          # 锁定 Mathlib 4 v4.36.0
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lake-manifest.json     # 完整依赖哈希锁定
│   ├── erdos_straus_lemmas.lean
│   └── verified_checker/      # 零 Mathlib 纯 Init 可执行校验器（es_verified_checker）
├── src/
│   ├── c/                     # 跨平台 64/128 位多线程 C 筛、es_compat.h 兼容层与 Makefile
│   └── python/                # 实验脚本、审计器与统一路径解析模块 es_paths.py
├── data/                      # 全部汇总 JSON / CSV / TSV（含 9,859 条合数证书与全阶段实验输出）
├── reports/                   # 完整中文研究报告（Stages 1–20）
└── archive_runtime/           # 本地运行时归档（.bin 进度轮、.exe 可执行文件、分片日志、release_assets；.gitignore 排除）
```

## 核心里程碑（Stages 1–20）

| 模块 | 核心结果 | 证据状态 |
| :--- | :--- | :--- |
| **Lean 4 形式化总库** | **`54 / 54`** 零 `sorry` 定理（`43` Mathlib 4 定理 + `11` 零 Mathlib 纯 `Init` 可执行 soundness 定理）：闭合模 24 素数归约、全部 `7/7` Salez 方程、Bradford `f(p)`、引擎不变式、2–3 QR 共谋及 `q = 7` 零加法规避 | 无条件机器内核证明（仅标准公理白名单） |
| **双轮全量 `10^19` 验证** | 异构进度轮 `G_9(47)` 与 `G_9(31)` 独立全量扫完 `[2, 10^19]`（`3.27 h` / `3.24 h`，`8.49–8.59×10^14 ints/s`，`0` 未解，`squares_skipped = 298,983,494` 逐位相等）；`9,859/9,859` 合数模反向证书零误杀；`522,782/522,782` 见证 100% 独立 Python 核验 | 经审计计算（单台非 ECC 主机边界诚实披露） |
| **Coppersmith/LLL 相变** | 揭示平凡短向量坍缩 `4cd(y+cp)-N = 4cdy-1`；反坍缩窗口下 `a=1` 恢复率 **`0/12 → 11/12`**，复现 **`ρ = 1`** 刀切相变悬崖（`9/10` vs `0/10`） | 定理 + FLINT LLL 实证（`n=32`） |
| **Lean 4 原生校验器（Stage 20）** | 零 Mathlib 纯 `Init` 构造式内核 + **`11/11`** 可执行 soundness 定理直编原生 `es_verified_checker`：**`34–42 ms`** 证明 **`9,859/9,859`** 条无穷剩余类定理（`∀ p ≡ 1 (mod 24), p ≡ rem (mod d) ⇒ ES p`），**`3.56–3.86 s`** 复核全量 **`522,782/522,782`** 条 `10^19` 见证（负例篡改双双拒绝） | Lean 4 编译原生二进制 |
| **零参数 QR 与双轨模型** | `C_q^{M24} / sqrt(ln M_q)` 拟合 `10^14` 达 **`0.9836–1.0407`**；双轨总失效率 `10^11` 达 **`0.9795–1.0913`**；揭示 `ℓ_1 < ℓ_min(q)` 100% 确定性锁死与 `r ≡ 1 (mod q)` 平凡 QR 高尾塌缩 | 精确子定律 + 条件启发式模型 |

## 跨平台一键复现（Windows / Linux / macOS）

```bash
# 1. 一键复现核验（纯 Python 3 标准库，自动执行：抽样验证 + Lean 原生校验器编译 +
#    9,859/9,859 无穷剩余类证书 + 负例篡改测试 + 跨平台 C 编译检查（含 -ftrapv -Werror））
python reproduce.py --quick

# 2. 复核全量 522,782 条 10^19 幸存素数见证（下载 Release 资产 witnesses_1e19_g9_m31_522782.tar.gz 后运行）
#    大小: 14,327,930 B (13.66 MiB)
#    SHA-256: db2edb2635095f4a15230f9b451338f68d22a75a0e963c5b3eb70a05569030ef
python reproduce.py --witnesses-archive witnesses_1e19_g9_m31_522782.tar.gz

# 3. 单独构建与运行零 Mathlib 的 Lean 4 原生校验器（需安装 elan）
cd lean4/verified_checker && lake build

# 4. 单独核验 43 条 Mathlib 4 定理库（需安装 elan，首次会拉取锁定版本的 Mathlib 缓存）
cd lean4 && lake exe cache get && lake build

# 5. 跨平台编译核心 C 引擎（Windows MinGW-w64 / Linux / macOS）
make -C src/c
make -C src/c stage18-trapv

# 6. 可选：安装 Python 分析依赖、重绘 4 张矢量图、重编译 A4 预印本 PDF
pip install -r requirements.txt
python preprint/generate_figures.py
# Windows: .\preprint\build.ps1   |   Unix/macOS: make -C preprint pdf
```

## 信任边界说明（TCB）

即使所有软件与形式化证明已实现跨平台确定性复现，仍须诚实披露两项方法论边界：
1. **硬件边界**：全量 `10^19` 扫描在单台非 ECC 消费级主机完成（尽管两套独立进度轮 `G_9(47)` 与 `G_9(31)` 跑出逐位相等的 `squares_skipped = 298,983,494` 与 `0` 未解，绝对消除静默比特翻转仍需异地独立机器/ECC 主机复跑）。
2. **前端筛逻辑边界**：`es_verified_checker` 已在 Lean 4 内核内闭合“合数无穷剩余类证书（`9,859` 条）+ 幸存素数见证（`522,782` 条）”，但前端 C 筛循环覆盖性与 `is_square64()` 仍依赖源码审计及双轮交叉核验，而非直接由 Lean 4 提取。

## 许可与引用

- **代码、Lean 4 证明与脚本**：采用 [MIT License](LICENSE)；**预印本手稿与图表**：CC-BY 4.0。
- 本地 `archive_runtime/`（`.bin` 进度轮、`.exe`、分片日志）已通过 `.gitignore` 自动排除；仅靠 `src/c/build_g9_wheel.c` 本地即可重建 `.bin` 进度轮。
- 后续可在 GitHub Release 上挂载 **Zenodo** 自动生成永久 DOI，便于 arXiv `math.NT` 与期刊引用。
