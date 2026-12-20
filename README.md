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
| 参考配置 | **128 个高性能 CPU 核心**、**256 GiB 内存**、2.5 PB 可用存储 |
| 预计用时 | 逐点求和的全量编译与重放约为 $10^{15}$ 年量级。新版分段扫描与 FFT 尚无可靠的全量用时估计 |
| 预计产物 | Lean 源码约 333 MB，全部 `.olean` 约 **1.23 PB** |

### 编译与重放进度

- **已编译并重放**　[阶段一](StageOne/Buthe/StageOne/LowBound.lean)的部分基础模块及首段样例、[完整证明的低段](StageThree/Psi094/Range34/Closed42.lean) $(11,10^{10}]$、[高度 16,384 以内的零点前缀](StageThree/Psi094/EM/Complete16384.lean)、[Q80 误差上界](StageThree/Psi094/Final/Q80Bound.lean)、[区间判号](StageTwo/Direct300/Kernel/LocalSiegel.lean)和[相邻端点联合验证](StageTwo/Direct300/Kernel/LocalEuler.lean)的样例、[高阶修正的误差证明](StageTwo/Direct300/Kernel/Quadrature.lean)与单节点样例、12 段的逐点求和缩小样例、[批量求值证明](StageThree/Psi094/Final/FourierCheck.lean)及 FFT 小样例。当前扫描器在最高高度段连续 1,024 个 $2^{-20}$ 网格格上生成空 Pack 并通过 `leanchecker`，编译约 147 秒，峰值 RSS 约 7.7 GiB，产物 22,752 字节。临时将共享系数页阈值从 32 改为 64 后，同一测试约 152 秒，产物仍为 22,752 字节。对应的共享包模块产物从 442,688 字节变为 442,568 字节。对 K80、4 高度单位的局部系数包，两种页阈值下同一模型均可供上下端复用，耗时分别约 486 秒和 482 秒，未见明显收益。完整 4 高度单位扫描运行 2 小时 43 分钟后仍未生成 Pack，RSS 约 7.6 GiB，cgroup OOM 计数为 0，随后停止。S9400 页面、完整阶段二切片以及完整定理仍未完成编译重放。
- **尚未完成全量编译和重放**　统一版本下的[阶段一全部任务](StageOne/StageOneIntegerRoot.lean)、[阶段二的 9,400 片](StageTwo/windows/)及[总装](StageTwo/Direct300/Verified.lean)、[阶段三的全部网格](StageThree/Grids/All.lean)和[最终定理](StageThree/Main.lean)。

### 证明思路

阶段一用整数端点检查独立覆盖 $(11,10^7]$。完整证明先用分段筛法检查到 $10^{10}$。在更高区间，Lean 用 512 位定点运算搜索 Hardy $Z$ 的变号区间，以图灵计数核对零点完整性。随后把 $(10^{10},10^{19}]$ [分成 12 段](StageThree/Psi094/Final/Assemble.lean)，复用 8 个零点前缀，在 $\log x$ 网格上用 32 点插值控制显式公式的上下界。

阶段二保留 $2^{-20}$ 的扫描网格，每个局部区间复用[狄利克雷和的泰勒系数](StageTwo/Direct300/Kernel/Moments.lean)。[扫描程序](StageTwo/Direct300/Kernel/Find.lean)只在能证明整段网格同号时跳过逐点判定。若截断项数变化或误差界不足，就继续细分到原网格上相邻的两点。发现变号后，Lean 二分到 Q80。内核联合检查相邻端点，必要时逐点复核。

扫描器自顶向下查找截断项数稳定且 Taylor 总误差预算达标的区间。它为该区间建立一次系数包，并在递归扫描中复用。选阶从一组有限候选中取满足累计余项不超过 $10^{-3}$ 的最小项数，区间越宽时通常需要更多系数。若截断项数变化或候选阶数预算不满足，扫描器继续细分。区间同号、Q80 端点判定和零点计数仍由既有 Lean 证明检查。

当黎曼–西格尔主和项数达到 8,192 且高度不超过 40,000,000,000 时，[高阶判号](StageTwo/Direct300/Kernel/HighSiegel.lean)用鞍点展开逼近围道修正。Lean 在 $[-6,6]$ 上分 1,536 段，每段用 [64 点求积](StageTwo/Direct300/Kernel/Rule.lean)。围道项的解析截断和求积误差合计至多 $10^{-38}$。定点运算和相位误差另行计入。若符号仍不确定，就回退到欧拉–麦克劳林公式。

12 段共用[同一套批量求值程序](StageThree/Psi094/Final/FourierBatch.lean)。每个检查块的 $n$ 格共用 $n+31$ 个节点。Lean 按节点数选择变换长度，用 [32 点频率插值](StageThree/Psi094/Final/Frequency.lean)分配不等距零点的贡献。两个方向分别使用原公式的权重，先合并各页带符号的复数系数，再用[基 2 FFT](StageThree/Psi094/Final/Radix.lean)求值。[蝶形运算](StageThree/Psi094/Final/FixedDisk.lean)使用 Q192 整数定点数。相邻 4 块可[共用初始频谱](StageThree/Psi094/Final/OrbitBatch.lean)，每组最多递推 3 次，并计入旋转与舍入误差。只有未通过批量检查的格子才会改用[直接求和](StageThree/Psi094/Final/SweepGrid.lean)。

### 使用的成果

- [Büthe 的论文](https://doi.org/10.1090/mcom/3264)给出目标界。[Chirre 与 Helfgott 的方法](https://arxiv.org/abs/2512.15709)及 Graham–Vaaler 带限逼近用于构造[显式公式的上下界](Shared/Opt/Stage3BandlimitedMain.lean)。
- [OAI 的 `riemannHypothesis` 定理](Shared/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)经 [OAIRHBridge](Shared/Opt/OAIRHBridge.lean) 接入高段论证，完整重放包含这项依赖。上游为 [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI)，采用 [Apache 2.0 许可](Shared/LICENSE.OAI)。
- [zeta](https://github.com/smmercuri/zeta)提供 Hardy $Z$、余项和区间算法。[PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd) 与 [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) 提供解析引理和宏。版本与授权见 [Shared/NOTICE](Shared/NOTICE) 和[依赖清单](Verify/lake-manifest.json)。

### Lean 依赖与最小信任基

- **Mathlib**　阶段一不依赖 Mathlib。完整验证使用 [`d13f23b723b8`](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612)。
- **公理**　[最终验收](Verify/Certified.lean)仅允许命题外延性 `propext`、经典选择公理 `Classical.choice` 和商类型公理 `Quot.sound`。

### 编译与重放

全项目统一使用 **Lean 4.34.1**。安装 Git 和 Elan 后，在根目录执行 `lake build` 可单独构建阶段一。要验证完整定理，从根目录运行以下命令。

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

阶段二默认按固定步长 $2^{-20}$ 扫描。如需单独补证，可在原切片中替换 `direct300_slice` 这一行。例如，[S0001](StageTwo/windows/S0001-S0100/S0001.lean) 的第 0 页可用以下两行将扫描步长减半。其余页保持原步长。

```lean
direct300_rescan fix0 16384 16399 1
direct300_repair 16384 5766770 17905 11683488 [page 0 => fix0]
```

也可在方括号内用 `left 起点 => 证书名` 或 `right 终点 => 证书名` 替换图灵计数的保护区。[补证入口](StageTwo/Direct300/Kernel/Compile.lean)保留 Q80 宽度、整片零点数和两侧图灵界检查。

[项目网站](https://hello094.site/)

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
| Reference system | **128 high-performance CPU cores**, **256 GiB of RAM** and 2.5 PB of usable storage |
| Estimated time | The direct sum baseline is on the order of $10^{15}$ years for a full build and replay. A reliable estimate for the full interval scan and FFT is pending |
| Estimated artifacts | About 333 MB of Lean source and **1.23 PB** of `.olean` files |

### Compilation and replay status

- **Compiled and replayed** — Selected [Stage One](StageOne/Buthe/StageOne/LowBound.lean) modules and an early batch sample, [the low range of the full proof](StageThree/Psi094/Range34/Closed42.lean) $(11,10^{10}]$, the [zero prefix through height 16,384](StageThree/Psi094/EM/Complete16384.lean), the [Q80 error bound](StageThree/Psi094/Final/Q80Bound.lean), examples of [interval sign checks](StageTwo/Direct300/Kernel/LocalSiegel.lean) and [joint endpoint verification](StageTwo/Direct300/Kernel/LocalEuler.lean), the [higher-order correction error proof](StageTwo/Direct300/Kernel/Quadrature.lean) and a single-node example, reduced direct sums in all 12 bands, the [batch evaluation proof](StageThree/Psi094/Final/FourierCheck.lean) and small FFT examples. On 1,024 consecutive $2^{-20}$ grid cells at the top height range, the current scanner emitted an empty `Pack` and passed `leanchecker` in about 147 seconds at about 7.7 GiB peak RSS. The artifact was 22,752 bytes. A temporary build using coefficient pages of 64 terms took about 152 seconds and produced the same 22,752-byte `Pack` artifact. The corresponding shared packet module changed from 442,688 to 442,568 bytes. For the K80 coefficient packet over a four-height-unit interval, one shared model served both endpoints in about 486 seconds with 32-term pages and 482 seconds with 64-term pages. This showed no significant gain. A full four-height-unit scan ran for 2 hours 43 minutes without emitting its `Pack`, at about 7.6 GiB RSS and with no cgroup OOM event, before it was stopped. The S9400 page, full Stage Two slices and the full theorem remain uncompiled and unreplayed.
- **Full compilation and replay pending** — [All Stage One tasks](StageOne/StageOneIntegerRoot.lean) under the unified toolchain, [all 9,400 Stage Two slices](StageTwo/windows/) and their [assembly](StageTwo/Direct300/Verified.lean), the [full Stage Three grid](StageThree/Grids/All.lean) and the [final theorem](StageThree/Main.lean).

### Proof strategy

Stage One independently covers $(11,10^7]$ with integer endpoint checks. The full proof uses a segmented sieve up to $10^{10}$. For the higher range, Lean finds sign changes of Hardy’s $Z$ using 512 fractional bits and checks completeness with Turing bounds. It splits $(10^{10},10^{19}]$ into [12 bands](StageThree/Psi094/Final/Assemble.lean), reuses 8 zero prefixes and applies 32-point interpolation on a $\log x$ grid to control the upper and lower explicit formulas.

Stage Two retains the $2^{-20}$ scan grid and reuses [Taylor coefficients of the Dirichlet sum](StageTwo/Direct300/Kernel/Moments.lean) within each local interval. The [scanner](StageTwo/Direct300/Kernel/Find.lean) skips individual evaluations only when it can certify a common sign throughout a grid segment. A change in cutoff or an inconclusive bound triggers subdivision down to adjacent grid points as needed. Lean bisects sign changes to Q80. The kernel checks the endpoints jointly and falls back to separate checks when needed.

The scanner works from wide intervals toward smaller ones. It accepts an interval for batching when the main-sum cutoff is stable and the accumulated Taylor remainder budget meets the threshold. It builds one coefficient packet for that interval and reuses it during recursive scanning. The degree is chosen from a finite candidate set as the smallest value whose accumulated remainder is at most $10^{-3}$. If the cutoff changes or no candidate meets the budget, the scanner subdivides further. Lean still checks interval signs, Q80 endpoint brackets and zero counts.

For a Riemann–Siegel main sum with at least 8,192 terms at heights up to 40,000,000,000, the [higher-order sign check](StageTwo/Direct300/Kernel/HighSiegel.lean) uses a saddle-point expansion for the contour correction. Lean divides $[-6,6]$ into 1,536 panels and applies a [64-point quadrature rule](StageTwo/Direct300/Kernel/Rule.lean) on each. Analytic truncation and quadrature contribute at most $10^{-38}$ to the contour error. The checker also accounts for fixed-point rounding and phase errors. Inconclusive signs fall back to Euler–Maclaurin summation.

All 12 bands use [one batch evaluator](StageThree/Psi094/Final/FourierBatch.lean). A block of $n$ cells shares $n+31$ nodes. Lean selects the transform length from the node count and uses [32-point frequency interpolation](StageThree/Psi094/Final/Frequency.lean) for irregularly spaced zeros. For each direction it applies the original weights, adds the signed complex coefficients across pages and evaluates the sum with a [radix-2 FFT](StageThree/Psi094/Final/Radix.lean). The [FFT butterflies](StageThree/Psi094/Final/FixedDisk.lean) use Q192 fixed-point integers. Groups of 4 adjacent blocks can [reuse the initial spectrum](StageThree/Psi094/Final/OrbitBatch.lean) with at most 3 phase updates per group. Lean accounts for rotation and rounding errors. Only cells that fail the batch check fall back to [direct summation](StageThree/Psi094/Final/SweepGrid.lean).

### Results and software used

- [Büthe’s paper](https://doi.org/10.1090/mcom/3264) gives the target bound. The [explicit formula bounds](Shared/Opt/Stage3BandlimitedMain.lean) use the approach of [Chirre and Helfgott](https://arxiv.org/abs/2512.15709) and the bandlimited approximants of Graham and Vaaler.
- The high-range argument uses the [OAI declaration `riemannHypothesis`](Shared/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) through [OAIRHBridge](Shared/Opt/OAIRHBridge.lean). Full replay includes this dependency from [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI), licensed under [Apache 2.0](Shared/LICENSE.OAI).
- [zeta](https://github.com/smmercuri/zeta) supplies Hardy’s $Z$, remainder bounds and interval arithmetic. [PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd) and [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) supply analytic lemmas and macros. See [Shared/NOTICE](Shared/NOTICE) and the [dependency lockfile](Verify/lake-manifest.json) for versions and attribution.

### Lean dependencies and minimal trust base

- **Mathlib** — Stage One has no Mathlib dependency. Full verification uses commit [`d13f23b723b8`](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612).
- **Axioms** — The [final check](Verify/Certified.lean) allows only propositional extensionality (`propext`), classical choice (`Classical.choice`) and quotient soundness (`Quot.sound`).

### Compilation and replay

Every stage uses **Lean 4.34.1**. With Git and Elan installed, run `lake build` at the repository root for Stage One alone. To verify the full theorem, start at the repository root and run the following commands.

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

Stage Two uses a fixed scan step of $2^{-20}$ by default. To rescan page 0 of [S0001](StageTwo/windows/S0001-S0100/S0001.lean) at half the step, replace its `direct300_slice` line with the two lines below. All other pages keep the original step.

```lean
direct300_rescan fix0 16384 16399 1
direct300_repair 16384 5766770 17905 11683488 [page 0 => fix0]
```

The bracketed list can also use `left start => proofName` or `right end => proofName` to replace a Turing buffer. [The replacement command](StageTwo/Direct300/Kernel/Compile.lean) still checks Q80 widths, the slice count and both Turing bounds.

[Project website](https://hello094.site/)
