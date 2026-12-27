# 埃尔德什–施特劳斯猜想 · 项目总纲 (Project GEMINI.md)

本项目聚焦于 **Erdős–Straus 猜想**（$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$，$n \ge 2$）的实验数学、形式化验证、高性能筛法与解析障碍研究。

- **作者 / 维护者**：严伟 (Wei Yan) · `wioyensun@gmail.com`
- **项目根目录**：`D:\GEMINI\埃尔德什-施特劳斯猜想`

## 1. 目录职责规范
- `preprint/`：A4 LaTeX 预印本交付物（`erdos_straus_preprint.pdf`、`.tex`、`references.bib`、`figures/*.pdf`、`generate_figures.py`、`verify_1e19_sample.py`、`erdos_straus_preprint_bundle.zip`）。
- `lean4/`：Lean 4.36.0 + Mathlib 4 形式化定理库（`erdos_straus_lemmas.lean`，`43 / 43` 零 `sorry`，凭证 `lean4_receipt.json`）。
- `src/c/`：原生 64/128 位多线程 C 引擎与进度轮生成器源码（`build_g9_wheel.c`、`stage15_g9_1e19_engine.c`、`stage18_hardened_1e19_engine.c`、`audit_composite_kills.c` 等）。
- `src/python/`：全阶段实验、审计与统计模型脚本（`stage17_qr_analytic_bounds.py`、`stage18_verify_all_witnesses.py`、`stage19_additive_avoidance.py` 等）。
- `data/`：全阶段汇总 JSON / CSV / TSV 数据。
- `papers/`：核心参考论文及技术摘录（`arXiv:1406.6307`、`arXiv:2509.00128`）。
- `reports/`：完整研究报告 `erdos_straus_research_report.md`（Stages 1–19）。
- `archive_runtime/`：大体积本地运行产物（`wheels/*.bin`、`bin/*.exe`、`campaign_shards/`），已通过 `.gitignore` 排除在 Git 版本库之外。

## 2. 当前已验证基线（截至 Stage 20）
- **Lean 4 形式化总库（`54 / 54`）**：`lean4/erdos_straus_lemmas.lean`（`43 / 43`，Mathlib 4）+ `lean4/verified_checker/`（`11 / 11` 零 Mathlib 纯 `Init` 构造式可执行 soundness 定理，直编原生 `es_verified_checker.exe`）；`34 ms` 核验 `9,859/9,859` 条无穷剩余类定理、`3.56 s` 核验全量 `522,782/522,782` 条 `10^19` `G_9(31)` 见证（`0` 失败，负例篡改双双 `exit=1` 拒绝）。
- **全量 `10^19` 验证**：`G_9(47)` 与 `G_9(31)` 双轮独立全量无反例完成（`squares_skipped = 298,983,494` 逐位一致，`9,859/9,859` 合数模反向证书零误杀，`522,782/522,782` 见证经 Python 任意精度独立核验）。
- **理论与统计**：Coppersmith/LLL 反坍缩窗口与 `ρ = 1` 相变悬崖；`C_q^{M24} / sqrt(ln M_q)` 零参数拟合 `10^14`（`0.9836–1.0407`）；双轨加法规避统一模型拟合 `10^11`（`0.9795–1.0913`），含 `q = 7` 零加法规避定理（Lean `#43`）、`ℓ_1 < ℓ_min(q)` 100% 确定性锁死与 `r ≡ 1 (mod q)` 平凡 QR 高尾塌缩。

## 3. 本机工具链路径
- **Python 3.13**：已装 `gmpy2`, `python-flint`, `sympy`, `numpy`, `scipy`, `mpmath`, `z3-solver`, `matplotlib`, `pymupdf`。
- **C 编译器（WinLibs GCC 16.2.0）**：`C:\Users\wioya\AppData\Local\Microsoft\WinGet\Packages\BrechtSanders.WinLibs.POSIX.UCRT_Microsoft.Winget.Source_8wekyb3d8bbwe\mingw64\bin\gcc.exe`（编译参数 `-O3 -march=native -pthread -static -lm`；注意 MinGW 无 `-lubsan`，溢出陷阱用 `-ftrapv -Wall -Wextra -Werror`）。
- **Lean 4.36.0 + Mathlib 4**：工程位于 `D:\GEMINI\yan-lean-mathlib`。
- **LaTeX**：MiKTeX (`pdflatex`, `bibtex`, `xelatex`, `lualatex`)。

## 4. 学术严谨性与工作纪律
- 严格区分三类证据：**无条件 Lean 4 机器证明定理**、**经审计有限范围计算（诚实标注单台非 ECC 主机与 C 代码未直接由 Lean 提取的 TCB 边界）**、**条件启发式模型（未闭合移位线性形式渐近与极端尾部跨模独立性）**。
- 禁用浮夸词（`完美/绝妙/顶级/秒杀`）；所有引用数值须直接读取 `data/` 或 `lean4/lean4_receipt.json`，严禁凭印象手填。
- PowerShell 5.1 环境下禁用 `&&` 与 `||`。

## 5. 可选后续方向
1. 初始化 Git 仓库并推送至 GitHub（搭配 Zenodo 生成 DOI），将真实仓库 URL 替换进 `preprint/erdos_straus_preprint.tex` 第 8 节与 Table 7 并重打 PDF；
2. 面向 arXiv `math.NT` 或 *Experimental Mathematics* 补充投稿格式微调；
3. 探索 `G_9(31)`/`G_10` 迈向 `10^20` 或 Lean 4 → C 已验证代码提取。
