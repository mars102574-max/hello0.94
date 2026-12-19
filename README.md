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

### 全量用时与产物外推

| 阶段与规模 | 全量用时及 `.olean` 外推 |
|---|---|
| 阶段一 · 25,000 个整数检查任务 | 串行约 **106 小时**，产物约 **63 MB**。 |
| 阶段二 · 9,400 片，约 $3.38\times10^{16}$ 个扫描格 | 扫描约 $1.08\times10^{10}$ 核年，证书约 **1.23 PB**，平均每片 131 GB。 |
| 阶段三 · 5,696,367,950,688 格，约 $1.14\times10^{23}$ 次格点与零点区间配对 | 求值约 $7.7\times10^{14}$ 核年，证明结构约 **17 GB**，另需阶段二证书。 |

**计算量主要集中在阶段三，存储需求主要集中在阶段二。** 即使每次配对仅需 1 纳秒，阶段三仍需约 362 万核年。按每个零点存两个 16 字节端点计算，仅原始坐标就约占 3.50 TB。

核年指一个 CPU 核心连续运行一年。表中用时按小样例线性外推，未计完整重放。阶段二只估算扫描，未计二分和备用求值。阶段二、三的用时不含内核验算。Lean 源码约 333 MB。产物大小按十进制单位粗估，未计公共模块、临时文件和重放空间。

样例在 Linux x86-64、16 个虚拟 CPU、16 GiB 内存的服务器上运行，单任务上限 12 GiB。抽测建议预留 40 GiB 可用磁盘，每次运行一个重型 Lean 进程。全量峰值内存和最低配置尚未测得。

<details>
<summary>外推依据</summary>

整数检查按首、中、末段各 10 个任务等权估算。零点扫描采用 4 个高度的平均求值时间，每点 10.14 秒。网格采用 32 个合成区间、4 格的求值速度，再按各段格数与零点前缀长度的乘积求和。产物大小按扣除空模块开销后的证书增量和证明树规模估算。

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

### Projected compute and storage

| Stage and workload | Projected compute and `.olean` storage |
|---|---|
| Stage One · 25,000 integer-check tasks | About **106 serial hours** and **63 MB**. |
| Stage Two · 9,400 slices, about $3.38\times10^{16}$ scan cells | About $1.08\times10^{10}$ core-years for the scan and **1.23 PB** of certificates, averaging 131 GB per slice. |
| Stage Three · 5,696,367,950,688 cells, about $1.14\times10^{23}$ cell–bracket pairs | About $7.7\times10^{14}$ core-years for evaluation and **17 GB** of proof structure, plus Stage Two certificates. |

**Stage Three dominates computation. Stage Two dominates storage.** Even at 1 nanosecond per pair, Stage Three would take about 3.62 million core-years. Storing only two 16-byte endpoints per zero would take about 3.50 TB.

One core-year means one CPU core running continuously for a year. The figures extrapolate linearly from small samples and exclude full replay. Times for Stages Two and Three exclude kernel checking. The Stage Two estimate covers scanning only, excluding bisection and fallback evaluation. Lean sources total about 333 MB. Storage estimates use decimal units and exclude shared modules, temporary files and replay space.

Samples ran on Linux x86-64 with 16 vCPUs, 16 GiB RAM and a 12 GiB limit per job. For sample runs, allow 40 GiB of free disk and run one heavy Lean process at a time. Full-run peak memory and minimum hardware requirements are unknown.

<details>
<summary>Basis for the projections</summary>

The integer estimate weights 10 tasks each from the start, middle and end equally. The zero scan averaged 10.14 seconds per sign evaluation across 4 heights. The grid estimate uses 32 synthetic brackets and 4 cells, scaled by the sum of cell count times prefix length over all bands. Storage estimates use the incremental certificate size after subtracting empty-module overhead and the size of the proof tree.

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
