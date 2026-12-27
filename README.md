# 埃尔德什–施特劳斯猜想研究项目

**作者**：严伟 (Wei Yan) · `wioyensun@gmail.com`  
**公开仓库**：<https://github.com/wioyensun/erdos-straus-1e19>

围绕开放问题 **Erdős–Straus 猜想**（$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$，$n \ge 2$）的系统性实验数学、**Lean 4.36.0** 形式化验证、**Coppersmith/LLL 相变分析**、**双轮异构 `10^19` 全量验证与审计**及 **QR 塌缩 / 双轨加法规避解析模型** 独立研究仓库。

## 目录结构

```text
埃尔德什-施特劳斯猜想/
├── preprint/                  # 独立 A4 预印本交付物（11 页 PDF、LaTeX、Bib、4 张矢量图、验证脚本、zip）
├── lean4/                     # Lean 4.36.0 + Mathlib 4 形式化定理库（43/43 零 sorry）与内核凭证
├── src/
│   ├── c/                     # 原生 64/128 位多线程 C 筛与 G_8 / G_9 进度轮构建源码
│   └── python/                # 实验脚本、审计器、Coppersmith/LLL 探针与双轨统计模型
├── data/                      # 全部汇总 JSON / CSV / TSV（含 9,859 条合数证书与全阶段实验输出）
├── papers/                    # 精读参考文献（arXiv:1406.6307, arXiv:2509.00128 及技术摘录）
├── reports/                   # 完整中文研究报告（Stages 1–19，链接已重映射至本项目目录）
├── archive_runtime/           # 本地运行时归档（.bin 进度轮、.exe 可执行文件、703 个分片日志；默认 .gitignore 忽略）
├── GEMINI.md                  # Antigravity 项目级指令（在新会话打开本目录时自动加载）
└── .gitignore                 # 已就绪，可直接 git init 推送 GitHub
```

## 核心里程碑（Stages 1–19）

| 模块 | 核心结果 | 证据状态 |
| :--- | :--- | :--- |
| **Lean 4 形式化库** | **`43 / 43`** 零 `sorry` 定理（10 族）：闭合模 24 素数归约、全部 `7/7` Salez 方程、Bradford `f(p)`、引擎不变式、2–3 QR 共谋及 `q = 7` 零加法规避 | 无条件机器内核证明（仅标准公理白名单） |
| **双轮全量 `10^19` 验证** | 异构进度轮 `G_9(47)` 与 `G_9(31)` 独立全量扫完 `[2, 10^19]`（`3.27 h` / `3.24 h`，`8.49–8.59×10^14 ints/s`，`0` 未解，`squares_skipped = 298,983,494` 逐位相等）；`9,859/9,859` 合数模反向证书零误杀；`522,782/522,782` 见证 100% 独立 Python 核验 | 经审计计算（单台非 ECC 主机边界诚实披露） |
| **Coppersmith/LLL 相变** | 揭示平凡短向量坍缩 `4cd(y+cp)-N = 4cdy-1`；反坍缩窗口下 `a=1` 恢复率 **`0/12 → 11/12`**，复现 **`ρ = 1`** 刀切相变悬崖（`9/10` vs `0/10`） | 定理 + FLINT LLL 实证（`n=32`） |
| **Lean 4 原生校验器（Stage 20）** | 零 Mathlib 纯 `Init` 构造式内核 + **`11/11`** 可执行 soundness 定理直编原生 `es_verified_checker.exe`： **`34 ms`** 证明 **`9,859/9,859`** 条无穷剩余类定理（`∀ p ≡ 1 (mod 24), p ≡ rem (mod d) ⇒ ES p`），**`3.56 s`** 复核全量 **`522,782/522,782`** 条 `10^19` 见证（负例篡改双双拒绝） | Lean 4 编译原生二进制（`54` 定理总库） |
| **零参数 QR 与双轨模型** | `C_q^{M24} / sqrt(ln M_q)` 拟合 `10^14` 达 **`0.9836–1.0407`**；双轨总失效率 `10^11` 达 **`0.9795–1.0913`**；揭示 `ℓ_1 < ℓ_min(q)` 100% 确定性锁死与 `r ≡ 1 (mod q)` 平凡 QR 高尾塌缩 | 精确子定律 + 条件启发式模型 |

## 快速复现命令

```powershell
# 1. 零依赖抽样验证 10^19（约 0.28 秒，仅需 Python 3 标准库）
python preprint\verify_1e19_sample.py --samples 200 --seed 2026

# 2. 从 data\ 重新生成 4 张矢量 PDF 图表
python preprint\generate_figures.py

# 3. 重编译 A4 预印本 PDF
.\preprint\build.ps1

# 4. 重新核验 Lean 4 形式化库（需本机 Lean 4.36 + yan-lean-mathlib）
python d:\GEMINI\yan-math-agent\.agents\skills\lean-verify\scripts\lean_checker.py --check lean4\erdos_straus_lemmas.lean --timeout 240
```

## 许可与开源建议

- **代码、Lean 4 证明与脚本**：采用 [MIT License](LICENSE)；**预印本手稿与图表**：建议采用 CC-BY 4.0。
- 本地 `archive_runtime/`（`.bin` 进度轮、`.exe`、分片日志）与第三方下载论文 `papers/` 已通过 `.gitignore` 自动排除；仅靠 `src/c/build_g9_wheel.c` 本地 `15–19 s` 即可重建 `.bin` 进度轮。
- 后续可在 GitHub Release 上挂载 **Zenodo** 自动生成永久 DOI，便于 arXiv `math.NT` 与期刊引用。
