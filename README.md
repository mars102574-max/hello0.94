# 0.94

[中文](#中文) · [English](#english)

## 中文

本项目用 Lean 形式化 [Jan Büthe 的 0.94 界](https://arxiv.org/abs/1511.02032)。对每个实数 $11 < x \le 10^{19}$，目标是证明

$$
|\psi(x)-x| \le \frac{47}{50}\sqrt{x}, \qquad
\psi(x)=\sum_{p^k\le x}\log p
$$

其中 $p$ 为素数，$k$ 为正整数。

**Q80 对零点定位误差留有充足余量。** 新增零点的证书要求区间宽度为 $2^{-80}$。按项目的最大零点数和最小截断高度保守计算，若全部 109,451,924,791 个新增零点都取得这样的证书，区间宽度对归一化误差的累计贡献小于 $5\times10^{-16}$，已由 [Lean 证明](StageThree/Psi094/Final/Q80Bound.lean)。

从零点定位精度看，预计 Q80 证书可以通过 Lean 编译和重放。[最终定理](Verify/Certified.lean)没有待填的证明参数，全量编译和重放尚未完成。

### 整体验证预算

| 项目 | 整体估算 |
|---|---|
| 参考配置 | **512 个物理 CPU 核心**、**8 TiB 内存**、**4 PB 可用存储** |
| 预计用时 | 按小样本粗估，全量编译与重放约需 $1.16\times10^{14}$ 核时，按 512 核理想并行折合约 **2,600 万年** |
| 预计产物 | Lean 源码约 333 MB，旧版全部 `.olean` 的外推值约为 **1.23 PB**。新版总量尚未实测 |

### 编译与重放进度

- **已编译并重放**　[阶段一](StageOne/Buthe/StageOne/LowBound.lean)的部分基础模块及首段样例、[完整证明的低段](StageThree/Psi094/Range34/Closed42.lean) $(11,10^{10}]$、[高度 16,384 以内的零点前缀](StageThree/Psi094/EM/Complete16384.lean)、[Q80 误差上界](StageThree/Psi094/Final/Q80Bound.lean)、[阶段二扫描器](StageTwo/Direct300/Kernel/Find.lean)的区间同号定理和非空 Q80 证书样例、[高阶求积误差证明](StageTwo/Direct300/Kernel/Quadrature.lean)及单节点样例、阶段三 12 段的缩小样例和 [FFT 批量求值](StageThree/Psi094/Final/FourierCheck.lean)的四块拼接样例。
- **尚未完成全量编译和重放**　统一版本下的[阶段一全部任务](StageOne/StageOneIntegerRoot.lean)、[阶段二的 9,400 片](StageTwo/windows/)及[总装](StageTwo/Direct300/Verified.lean)、[阶段三的全部网格](StageThree/Grids/All.lean)和[最终定理](StageThree/Main.lean)。S0001 第 0 页和 S9400 的一对 Q80 端点只做了 Lean 数值测试。

### 证明思路

阶段一用整数端点检查独立覆盖 $(11,10^7]$。完整证明先用分段筛法检查到 $10^{10}$。在更高区间，Lean 用 512 位定点运算搜索 Hardy $Z$ 的变号区间，以图灵计数核对零点完整性。随后把 $(10^{10},10^{19}]$ [分成 12 段](StageThree/Psi094/Final/Assemble.lean)，复用 8 个零点前缀，在 $\log x$ 网格上用 32 点插值控制显式公式的上下界。

阶段二的 9,400 片共用[同一个扫描器](StageTwo/Direct300/Kernel/Find.lean)，无需外部零点表。扫描步长为 $2^{-20}$。Lean 根据区间半径和主和项数选取[泰勒系数](StageTwo/Direct300/Kernel/Moments.lean)的数量，使狄利克雷和的截断误差上界不超过 $2^{-128}$。每个子区间用[中点展开](StageTwo/Direct300/Kernel/Centered.lean)保留函数值和一阶项的抵消，并单独包住二次及以上的余项。只有整段网格同号时才跳过逐点判定。

高段出现变号时，Lean 在三个高度上近似计算围道修正，用[二次插值](StageTwo/Direct300/Kernel/Proposal.lean)预测一对相邻的 Q80 端点。两个端点都要用完整高阶公式复核，复核不通过时回到逐点二分。系数构建和[求积](StageTwo/Direct300/Kernel/IntegralSum.lean)可并行执行，Lean 已证明两者与原有串行求和结果相同。最终证书仍由内核检查端点符号、区间分离性和两侧图灵计数。

当黎曼–西格尔主和项数达到 8,192 且高度不超过 40,000,000,000 时，[高阶判号](StageTwo/Direct300/Kernel/HighSiegel.lean)用鞍点展开逼近围道修正。Lean 在 $[-6,6]$ 上分 1,536 段，每段用 [64 点求积](StageTwo/Direct300/Kernel/Rule.lean)。围道项的解析截断和求积误差合计至多 $10^{-38}$。定点运算和相位误差另行计入。若符号仍不确定，就回退到欧拉–麦克劳林公式。

12 段共用[同一套批量求值程序](StageThree/Psi094/Final/FourierBatch.lean)。每个检查块的 $n$ 格共用 $n+31$ 个节点。Lean 按节点数选择变换长度，用 [32 点频率插值](StageThree/Psi094/Final/Frequency.lean)分配不等距零点的贡献。两个方向分别使用原公式的权重，先合并各页带符号的复数系数，再用[基 2 FFT](StageThree/Psi094/Final/Radix.lean)求值。[蝶形运算](StageThree/Psi094/Final/FixedDisk.lean)使用 Q192 整数定点数。相邻 4 块可[共用初始频谱](StageThree/Psi094/Final/OrbitBatch.lean)，每组最多递推 3 次，并计入旋转与舍入误差。只有未通过批量检查的格子才会改用[直接求和](StageThree/Psi094/Final/SweepGrid.lean)。

### 致谢

感谢以下研究者和开源项目的贡献者分享论文、代码与实测资料。

- **Jan Büthe** 在[论文](https://doi.org/10.1090/mcom/3264)中给出了本项目要形式化的 0.94 界。
- **[Chirre 与 Helfgott](https://arxiv.org/abs/2512.15709)** 的方法和 **Graham 与 Vaaler** 的带限逼近为构造[显式公式的上下界](Shared/Opt/Stage3BandlimitedMain.lean)提供了理论基础。
- **OpenAI** 和 [openai/math](https://github.com/openai/math) 的贡献者开源了黎曼猜想的 Lean 形式化代码。高段论证通过 [OAIRHBridge](Shared/Opt/OAIRHBridge.lean) 引用 [`riemannHypothesis` 定理](Shared/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)，完整重放包含这项依赖。参见[上游源码](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)、[固定版本](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI)和 [Apache 2.0 许可](Shared/LICENSE.OAI)。
- **[zeta](https://github.com/smmercuri/zeta)** 提供 Hardy $Z$ 函数、余项界和区间算法。**[PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd)** 提供解析引理，**[LeanArchitect](https://github.com/hanwenzhu/LeanArchitect)** 提供 Lean 宏。版本与授权见 [Shared/NOTICE](Shared/NOTICE) 和[依赖清单](Verify/lake-manifest.json)。
- **[COH2357/goldbach-094-cert](https://github.com/COH2357/goldbach-094-cert)** 的维护者和贡献者整理并公开了 Büthe 0.94 界的研究资料。他们对数值证书方案的分析和 Lean 内核实测记录为本项目评估验证成本提供了参考。
- **[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)** 的维护者和贡献者建设了数学猜想协作平台，公开了研究路线、引理清单、Lean 证明源码和核验流程。项目快照收录于 [Zenodo](https://doi.org/10.5281/zenodo.25247742)。

### Lean 依赖与最小信任基

- **Mathlib**　阶段一不依赖 Mathlib。完整验证使用 [`d13f23b723b8`](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612)。
- **公理**　[最终验收](Verify/Certified.lean)仅允许命题外延性 `propext`、经典选择公理 `Classical.choice` 和商类型公理 `Quot.sound`。

### 编译与重放

全项目统一使用 **Lean 4.34.1**。安装 Git 和 Elan 后，在根目录执行 `lake build` 可单独构建阶段一。要验证完整定理，从根目录运行以下命令。

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

阶段二[组装页面](StageTwo/Direct300/Kernel/Compile.lean)时将小于 64 页的子树直接写入上级表达式，保留每页的零点数据和检查。默认逐个验证零点。可在切片命令前加 `set_option direct300.packPages true`，将每个正文页的 Q80 端点偏移和标记[编码为一个整数](StageTwo/Direct300/Kernel/Packed.lean)，由内核解码并整页验证。整页验证可能提高单次内存峰值。

阶段二默认按固定步长 $2^{-20}$ 扫描。如需单独补证，可在原切片中替换 `direct300_slice` 这一行。例如，[S0001](StageTwo/windows/S0001-S0100/S0001.lean) 的第 0 页可用以下两行将扫描步长减半。其余页保持原步长。

```lean
direct300_rescan fix0 16384 16399 1
direct300_repair 16384 5766770 17905 11683488 [page 0 => fix0]
```

也可在方括号内用 `left 起点 => 证书名` 或 `right 终点 => 证书名` 替换图灵计数的保护区。[补证入口](StageTwo/Direct300/Kernel/Compile.lean)保留 Q80 宽度、整片零点数和两侧图灵界检查。

---

## English

This project formalizes [Jan Büthe’s 0.94 bound](https://arxiv.org/abs/1511.02032) in Lean. For every real $11 < x \le 10^{19}$, the target is

$$
|\psi(x)-x| \le \frac{47}{50}\sqrt{x}, \qquad
\psi(x)=\sum_{p^k\le x}\log p
$$

where $p$ ranges over primes and $k$ over positive integers.

**Q80 leaves ample margin for zero localization.** Each new zero certificate has width $2^{-80}$. Using the largest zero count and smallest cutoff in the project, [a Lean proof](StageThree/Psi094/Final/Q80Bound.lean) bounds the combined contribution of bracket widths to the normalized error by less than $5\times10^{-16}$, provided all 109,451,924,791 new zeros have such certificates.

On localization precision alone, we expect Q80 certificates to pass Lean compilation and replay. The [final theorem](Verify/Certified.lean) has no outstanding proof parameters. Full compilation and replay are pending.

### Overall verification budget

| Item | Overall estimate |
|---|---|
| Reference system | **512 physical CPU cores**, **8 TiB of RAM** and **4 PB of usable storage** |
| Estimated time | Small-sample extrapolation of $1.16\times10^{14}$ core-hours for a full build and replay, or about **26 million years** with ideal parallelism across 512 cores |
| Estimated artifacts | About 333 MB of Lean source. The previous projection for all `.olean` files was **1.23 PB**. The current total is unmeasured |

### Compilation and replay status

- **Compiled and replayed** — Selected [Stage One](StageOne/Buthe/StageOne/LowBound.lean) modules and an early batch sample, [the low range of the full proof](StageThree/Psi094/Range34/Closed42.lean) $(11,10^{10}]$, the [zero prefix through height 16,384](StageThree/Psi094/EM/Complete16384.lean), the [Q80 error bound](StageThree/Psi094/Final/Q80Bound.lean), an interval sign theorem and a nonempty Q80 certificate from the [Stage Two scanner](StageTwo/Direct300/Kernel/Find.lean), the [higher-order quadrature error proof](StageTwo/Direct300/Kernel/Quadrature.lean) and a single-node example, reduced examples in all 12 bands and a four-block [FFT](StageThree/Psi094/Final/FourierCheck.lean) example.
- **Full compilation and replay pending** — [All Stage One tasks](StageOne/StageOneIntegerRoot.lean) under the unified toolchain, [all 9,400 Stage Two slices](StageTwo/windows/) and their [assembly](StageTwo/Direct300/Verified.lean), the [full Stage Three grid](StageThree/Grids/All.lean) and the [final theorem](StageThree/Main.lean). The first page of S0001 and one Q80 bracket in S9400 have undergone numerical tests in Lean only.

### Proof strategy

Stage One independently covers $(11,10^7]$ with integer endpoint checks. The full proof uses a segmented sieve up to $10^{10}$. For the higher range, Lean finds sign changes of Hardy’s $Z$ using 512 fractional bits and checks completeness with Turing bounds. It splits $(10^{10},10^{19}]$ into [12 bands](StageThree/Psi094/Final/Assemble.lean), reuses 8 zero prefixes and applies 32-point interpolation on a $\log x$ grid to control the upper and lower explicit formulas.

All 9,400 Stage Two slices use [one scanner](StageTwo/Direct300/Kernel/Find.lean) with a $2^{-20}$ grid and no external zero table. Lean chooses the number of [Taylor coefficients](StageTwo/Direct300/Kernel/Moments.lean) from the interval radius and the number of terms in the Dirichlet sum, bounding its Taylor truncation error by $2^{-128}$. A [midpoint expansion](StageTwo/Direct300/Kernel/Centered.lean) keeps cancellations in the value and slope and bounds the remaining terms separately. The scanner skips individual evaluations only when it can certify a common sign across the grid segment.

At high ordinates, Lean samples the contour correction at three heights and uses [quadratic interpolation](StageTwo/Direct300/Kernel/Proposal.lean) to propose adjacent Q80 endpoints. It checks both endpoints with the full higher-order formula and falls back to pointwise bisection if confirmation fails. Coefficient construction and [quadrature](StageTwo/Direct300/Kernel/IntegralSum.lean) can run in parallel. Lean proves that both return the same results as their sequential sums. The kernel checks the endpoint signs, interval separation and both Turing bounds in the final certificate.

For a Riemann–Siegel main sum with at least 8,192 terms at heights up to 40,000,000,000, the [higher-order sign check](StageTwo/Direct300/Kernel/HighSiegel.lean) uses a saddle-point expansion for the contour correction. Lean divides $[-6,6]$ into 1,536 panels and applies a [64-point quadrature rule](StageTwo/Direct300/Kernel/Rule.lean) on each. Analytic truncation and quadrature contribute at most $10^{-38}$ to the contour error. The checker also accounts for fixed-point rounding and phase errors. Inconclusive signs fall back to Euler–Maclaurin summation.

All 12 bands use [one batch evaluator](StageThree/Psi094/Final/FourierBatch.lean). A block of $n$ cells shares $n+31$ nodes. Lean selects the transform length from the node count and uses [32-point frequency interpolation](StageThree/Psi094/Final/Frequency.lean) for irregularly spaced zeros. For each direction it applies the original weights, adds the signed complex coefficients across pages and evaluates the sum with a [radix-2 FFT](StageThree/Psi094/Final/Radix.lean). The [FFT butterflies](StageThree/Psi094/Final/FixedDisk.lean) use Q192 fixed-point integers. Groups of 4 adjacent blocks can [reuse the initial spectrum](StageThree/Psi094/Final/OrbitBatch.lean) with at most 3 phase updates per group. Lean accounts for rotation and rounding errors. Only cells that fail the batch check fall back to [direct summation](StageThree/Psi094/Final/SweepGrid.lean).

### Acknowledgments

We thank the following researchers and open-source contributors for sharing their research, code and benchmarks.

- **Jan Büthe** proved the 0.94 bound we aim to formalize. See [the original paper](https://doi.org/10.1090/mcom/3264).
- **[Chirre and Helfgott](https://arxiv.org/abs/2512.15709)** developed the method we use with the bandlimited approximations of **Graham and Vaaler** to derive [upper and lower bounds for the explicit formula](Shared/Opt/Stage3BandlimitedMain.lean).
- **OpenAI** and the contributors to [openai/math](https://github.com/openai/math) shared their Lean formalization of the Riemann hypothesis. Our high-range argument uses the [`riemannHypothesis` theorem](Shared/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) through [OAIRHBridge](Shared/Opt/OAIRHBridge.lean). Full replay includes this dependency. See the [upstream source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean), [pinned revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI) and [Apache 2.0 license](Shared/LICENSE.OAI).
- **[zeta](https://github.com/smmercuri/zeta)** supplies Hardy’s $Z$ function, remainder bounds and interval arithmetic. **[PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd)** supplies analytic lemmas, and **[LeanArchitect](https://github.com/hanwenzhu/LeanArchitect)** provides Lean macros. See [Shared/NOTICE](Shared/NOTICE) and the [dependency lockfile](Verify/lake-manifest.json) for versions and attribution.
- The maintainers and contributors of **[COH2357/goldbach-094-cert](https://github.com/COH2357/goldbach-094-cert)** shared their research on Büthe’s 0.94 bound. Their analysis of numerical certificates and Lean kernel benchmarks helped us estimate verification costs.
- The maintainers and contributors of **[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)** built the Open Conjecture Platform and shared its research roadmap, catalogue of lemmas, Lean proofs and verification workflow. Project snapshots are archived on [Zenodo](https://doi.org/10.5281/zenodo.25247742).

### Lean dependencies and minimal trust base

- **Mathlib** — Stage One has no Mathlib dependency. Full verification uses commit [`d13f23b723b8`](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612).
- **Axioms** — The [final check](Verify/Certified.lean) allows only propositional extensionality (`propext`), classical choice (`Classical.choice`) and quotient soundness (`Quot.sound`).

### Compilation and replay

Every stage uses **Lean 4.34.1**. With Git and Elan installed, run `lake build` at the repository root for Stage One alone. To verify the full theorem, start at the repository root and run the following commands.

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

During [Stage Two assembly](StageTwo/Direct300/Kernel/Compile.lean), subtrees of fewer than 64 pages are inlined into the parent expression. Each page retains its data and checks. The default mode verifies one zero at a time. Setting `set_option direct300.packPages true` before a slice command [encodes each body page](StageTwo/Direct300/Kernel/Packed.lean) as one integer containing Q80 offsets and flags. The kernel decodes and checks the entire page at once, which can increase peak memory.

Stage Two uses a fixed scan step of $2^{-20}$ by default. To rescan page 0 of [S0001](StageTwo/windows/S0001-S0100/S0001.lean) at half the step, replace its `direct300_slice` line with the two lines below. All other pages keep the original step.

```lean
direct300_rescan fix0 16384 16399 1
direct300_repair 16384 5766770 17905 11683488 [page 0 => fix0]
```

The bracketed list can also use `left start => proofName` or `right end => proofName` to replace a Turing buffer. [The replacement command](StageTwo/Direct300/Kernel/Compile.lean) still checks Q80 widths, the slice count and both Turing bounds.
