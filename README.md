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

**按当前实现，完整编译和重放远超单机可行范围。** 下表是一套容量规划假设，尚无经过全量验证的最低配置。

| 项目 | 整体估算 |
|---|---|
| 参考配置 | Linux x86-64、Lean 4.34.1。按一台 16 核计算节点（Xeon Platinum 8269CY 同级）、256 GiB 内存、2.5 PB 可用共享存储估算。 |
| 预计用时 | 按独立任务并行编译、最终串行重放估算，约 **$3.7\times10^{16}$ 年**，总计算量约 $4.7\times10^{16}$ 核年。 |
| 预计产物 | Lean 源码约 333 MB，全部 `.olean` 约 **1.23 PB**。存储预算按产物的约两倍预留，包含依赖、临时文件和重放空间。 |

<details>
<summary>估算依据与限制</summary>

按 12 个并行计算进程、每个预留 16 GiB，另留 64 GiB 规划内存。用小规模合成网格的编译和模块重放耗时扣除空数据对照的固定开销，再按约 $1.14\times10^{23}$ 次格点与零点区间配对外推。并行编译时间按最长任务估算，重放时间按全部工作量估算。实际的全库导入内存峰值、磁盘读写和跨模块开销尚未测得。以上数字只表示数量级。

</details>

### 编译与重放进度

- **已编译并重放**　[阶段一](StageOne/Buthe/StageOne/LowBound.lean)的部分基础模块及首段样例、[完整证明的低段](StageThree/Psi094/Range34/Closed42.lean) $(11,10^{10}]$、[高度 16,384 以内的零点前缀](StageThree/Psi094/EM/Complete16384.lean)、[Q80 误差上界](StageThree/Psi094/Final/Q80Bound.lean)和单零点样例。
- **尚未完成全量编译和重放**　统一版本下的[阶段一全部任务](StageOne/StageOneIntegerRoot.lean)、[阶段二的 9,400 片](StageTwo/windows/)及[总装](StageTwo/Direct300/Verified.lean)、[阶段三的全部网格](StageThree/Grids/All.lean)和[最终定理](StageThree/Main.lean)。

### 证明思路

阶段一用整数端点检查独立覆盖 $(11,10^7]$。完整证明先用分段筛法检查到 $10^{10}$。在更高区间，Lean 用 512 位定点运算搜索 Hardy $Z$ 的变号区间，以图灵计数核对零点完整性。随后把 $(10^{10},10^{19}]$ [分成 12 段](StageThree/Psi094/Final/Assemble.lean)，复用 8 个零点前缀，在 $\log x$ 网格上用 32 点插值控制显式公式的上下界。

### 使用的成果

- [Büthe 的论文](https://doi.org/10.1090/mcom/3264)给出目标界。[Chirre 与 Helfgott 的方法](https://arxiv.org/abs/2512.15709)及 Graham–Vaaler 带限逼近用于构造[显式公式的上下界](Shared/Opt/Stage3BandlimitedMain.lean)。
- [OAI 的 `riemannHypothesis` 定理](Shared/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)经 [OAIRHBridge](Shared/Opt/OAIRHBridge.lean) 接入高段论证，完整重放包含这项依赖。
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)提供分析和数论基础。[zeta](https://github.com/smmercuri/zeta)提供 Hardy $Z$、余项和区间算法。[PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd) 与 [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) 提供解析引理和宏。版本与授权见 [Shared/NOTICE](Shared/NOTICE) 和[依赖清单](Verify/lake-manifest.json)。

### 编译与重放

全项目统一使用 **Lean 4.34.1**。安装 Git 和 Elan 后，在根目录执行 `lake build` 可单独构建阶段一。要验证完整定理，从根目录运行以下命令。

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

[验收模块](Verify/Certified.lean)直接写出不等式，检查 [StageThree.main](StageThree/Main.lean) 和 `Psi094.Verified.psi094` 只依赖 `propext`、`Classical.choice`、`Quot.sound`，再从空环境重放目标及其导入声明。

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

**The full build and replay are far beyond practical single-machine limits with the current implementation.** The figures below describe a planning scenario. Minimum hardware requirements have yet to be established by a full run.

| Item | Overall estimate |
|---|---|
| Reference system | Linux x86-64 and Lean 4.34.1 on one 16-core compute node comparable to a Xeon Platinum 8269CY, with 256 GiB of RAM and 2.5 PB of usable shared storage. |
| Elapsed time | About **$3.7\times10^{16}$ years** assuming parallel compilation of independent jobs and serial final replay, with total work of about $4.7\times10^{16}$ core-years. |
| Artifacts | About 333 MB of Lean source and **1.23 PB** of `.olean` files. The storage budget is roughly twice that size to allow for dependencies, temporary files and replay. |

<details>
<summary>Assumptions and limits</summary>

The RAM budget allows 16 GiB for each of 12 concurrent workers and 64 GiB of headroom. The estimate scales compilation and module replay of small synthetic grids to about $1.14\times10^{23}$ cell–bracket pairs after subtracting the cost of an empty input. The longest job determines parallel build time. Replay covers the full workload. Peak memory for importing the full library, disk I/O and cross-module overhead remain unmeasured. These are order-of-magnitude estimates.

</details>

### Compilation and replay status

- **Compiled and replayed** — Selected [Stage One](StageOne/Buthe/StageOne/LowBound.lean) modules and an early batch sample, [the low range of the full proof](StageThree/Psi094/Range34/Closed42.lean) $(11,10^{10}]$, the [zero prefix through height 16,384](StageThree/Psi094/EM/Complete16384.lean), the [Q80 error bound](StageThree/Psi094/Final/Q80Bound.lean) and a one-zero example.
- **Full compilation and replay pending** — [All Stage One tasks](StageOne/StageOneIntegerRoot.lean) under the unified toolchain, [all 9,400 Stage Two slices](StageTwo/windows/) and their [assembly](StageTwo/Direct300/Verified.lean), the [full Stage Three grid](StageThree/Grids/All.lean) and the [final theorem](StageThree/Main.lean).

### Proof strategy

Stage One independently covers $(11,10^7]$ with integer endpoint checks. The full proof uses a segmented sieve up to $10^{10}$. For the higher range, Lean finds sign changes of Hardy’s $Z$ using 512 fractional bits and checks completeness with Turing bounds. It splits $(10^{10},10^{19}]$ into [12 bands](StageThree/Psi094/Final/Assemble.lean), reuses 8 zero prefixes and applies 32-point interpolation on a $\log x$ grid to control the upper and lower explicit formulas.

### Results and software used

- [Büthe’s paper](https://doi.org/10.1090/mcom/3264) gives the target bound. The [explicit formula bounds](Shared/Opt/Stage3BandlimitedMain.lean) use the approach of [Chirre and Helfgott](https://arxiv.org/abs/2512.15709) and the bandlimited approximants of Graham and Vaaler.
- The high-range argument uses the [OAI declaration `riemannHypothesis`](Shared/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) through [OAIRHBridge](Shared/Opt/OAIRHBridge.lean). Full replay includes this dependency.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) provides analysis and number theory. [zeta](https://github.com/smmercuri/zeta) supplies Hardy’s $Z$, remainder bounds and interval arithmetic. [PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd) and [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) supply analytic lemmas and macros. See [Shared/NOTICE](Shared/NOTICE) and the [dependency lockfile](Verify/lake-manifest.json) for versions and attribution.

### Compilation and replay

Every stage uses **Lean 4.34.1**. With Git and Elan installed, run `lake build` at the repository root for Stage One alone. To verify the full theorem, start at the repository root and run the following commands.

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

[Certified.lean](Verify/Certified.lean) states the inequality directly and checks that [StageThree.main](StageThree/Main.lean) and `Psi094.Verified.psi094` use only `propext`, `Classical.choice` and `Quot.sound`. The replay step checks the target and its imports from an empty environment.

[Project website](https://hello094.site/)
