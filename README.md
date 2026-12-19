# 0.94

[中文](#中文) · [English](#english)

## 中文

本项目用 Lean 形式化 [Jan Büthe 的 0.94 界](https://arxiv.org/abs/1511.02032)。对每个实数 $11 < x \le 10^{19}$，目标是证明

$$
|\psi(x)-x| \le \frac{47}{50}\sqrt{x}, \qquad
\psi(x)=\sum_{p^k\le x}\log p
$$

其中 $p$ 为素数，$k$ 为正整数。

**最终定理已有源码，全量证明尚未验证。** [最终入口](Verify/Certified.lean)没有待填的证明参数。按当前算法和样例速度，全量运行远超现有单机能力。任何一个零点或网格检查失败，都会阻止依赖它的定理通过。

### 证明思路与进度

| 部分 | 证明思路 | 已完成的验证 | 未完成的验证 |
|---|---|---|---|
| [阶段一](StageOne/Buthe/StageOne/LowBound.lean) | 在素数幂处累加对数的有理上下界，检查整数跳点及单侧极限，覆盖 $(11,10^7]$。 | 原项目记录为已完成。本次复测基础样例和首、中、末各 10 个任务。 | 本次没有重跑全部 25,000 个任务和[阶段一审计](StageOne/Buthe/StageOne/Audit.lean)。 |
| [完整证明的低段](StageThree/Psi094/Range34/Closed42.lean) | 完整入口使用独立的分段筛法，从 11 直接覆盖到 $10^{10}$。 | 既有日志记录该低段和[高度 16,384 以下的 17,905 个零点](StageThree/Psi094/EM/Complete16384.lean)均已编译、重放。 | 本次未重新验证这两条完整依赖链。 |
| [阶段二](StageTwo/windows/) | 在高度 $(16\,384,32\,200\,000\,000]$ 搜索 Hardy $Z$ 函数的变号区间。Lean 检查符号、分离性和两侧图灵计数，按重数核对 109,451,924,791 个零点。 | Q80 单零点样例通过内核检查和模块重放。既有测试抽查了全部 9,400 片的保护区相位、最高段符号及一个实际低段区间。 | 当前固定精度版没有完成任一整片的端到端认证，尚缺全部 9,400 片及[总装](StageTwo/Direct300/Verified.lean)。 |
| [阶段三](StageThree/Psi094/Final/Assemble.lean) | 在 $(10^{10},10^{19}]$ 上分 12 段，复用 8 个零点前缀。显式公式给出上下界，对 $\log x$ 网格做 32 点插值，计入静态项、零点区间宽度和数值误差。 | 12 段端点覆盖、各段一格的缩小样例、5 格拼接和拒绝错误输入的测试已通过。 | 尚未用完整零点列表核对 [5,696,367,950,688 格](StageThree/Grids/All.lean)，也未完成最终构建和全依赖重放。 |

零点高度与不等式变量 $x$ 是两个不同的量。[搜索器](StageTwo/Direct300/Kernel/Find.lean)每单位高度固定扫描 $2^{20}$ 格，使用 512 位小数定点运算，把新证书的端点收窄至相邻 Q80 坐标。黎曼–西格尔余项不足以判定符号时，改用[欧拉–麦克劳林求值](StageTwo/Direct300/Kernel/Euler.lean)。候选由 Lean 生成，无需外部零点表。[振荡检查](StageThree/Psi094/Final/Cells.lean)的步长为 $2^{-38}$，三角函数误差上限为 $2^{-128}$，累加时按 Q192 向外舍入。

### 使用的成果

- [Büthe 的论文](https://doi.org/10.1090/mcom/3264)给出目标界。[Chirre 和 Helfgott 的方法](https://arxiv.org/abs/2512.15709)及 Graham–Vaaler 的带限逼近用于构造[显式公式的上下界](Shared/Opt/Stage3BandlimitedMain.lean)。
- [OAI 的临界线定理源码](Shared/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)中的 `riemannHypothesis` 经由 [OAIRHBridge](Shared/Opt/OAIRHBridge.lean) 接入高段显式公式。完整验证需要连同这项依赖一起重放。
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)提供实分析和数论基础。[zeta](https://github.com/smmercuri/zeta)提供 Hardy $Z$、余项和区间算法。[PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd) 与 [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) 提供解析数论引理和依赖的宏。版本与授权见 [Shared/NOTICE](Shared/NOTICE) 和 [Verify 锁定清单](Verify/lake-manifest.json)。

### 怎样验证

需要 Git、Elan 和相应版本的 Lean。仓库根目录的 `lake build` 只构建阶段一，使用 Lean 4.36.0。完整证明使用 Lean 4.34.1，从仓库根目录运行以下命令。

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

[验收模块](Verify/Certified.lean)直接写出不等式，并检查 [StageThree.main](StageThree/Main.lean) 与 `Psi094.Verified.psi094` 的公理依赖，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。第二条命令从空环境重放目标及其导入声明。当前仅测试过构建入口的代表模块、公理检查正反例和单模块重放。

### 机器、用时和产物

测试机为 Linux x86-64，16 个 Xeon Platinum 8269CY 虚拟 CPU，约 16 GiB 内存，120 GB 磁盘，无交换空间。单任务限制为 12 GiB。抽测建议从 **16 GiB 内存、40 GiB 可用磁盘、一次一个重型 Lean 进程**起步。零点样例峰值 RSS 约 10.9 GiB，包含共享映射。依赖缓存约 7.7 GiB，两版 Lean 工具链共约 6.0 GiB。全量运行的峰值内存和最低硬件配置尚未测得。

| 工作 | 实测 | 按当前实现外推的串行用时 |
|---|---|---|
| 阶段一整数检查 | 每组 10 个任务，从 A00001、A12001 和 A24991 开始。分别为 13.98、139.69、262.83 秒。 | 三组等权，25,000 个任务约 96 小时，另计拼装与重放。 |
| 阶段二扫描 | 高度范围四等分，各取中点附近一个位置，符号求值平均 10.14 秒。 | 含每片两侧各 64 单位保护区，约 $3.38\times10^{16}$ 个扫描格，按样例均值约 $1.08\times10^{10}$ 核年。未计二分、备用求值、内核检查和重放。 |
| 阶段三网格 | 32 个合成零点区间、4 格，Lean 求值 27.375 秒。 | 各段格数乘对应前缀长度再求和，约 $1.14\times10^{23}$ 个“格与零点区间”组合。按样例速度约 $7.7\times10^{14}$ 核年。即使每个组合只需 1 纳秒，也约需 362 万核年。 |

这些数字用于判断数量级。核年指单个 CPU 核心连续工作一年。小样例无法预测全量调度、缓存和失败重试的影响，完整编译加重放没有可靠的完工日期。

| 存储对象 | 实测或估计 |
|---|---|
| 源码 | 17,379 个 Lean 文件，约 333 MB，不含 Git 历史和依赖。 |
| 阶段一批次 | 扣除空模块开销，按 30 个任务外推，整数检查批次的 `.olean` 约 60 MB。 |
| 阶段二证书 | $(14,15]$ 内一个零点的样例编译 90.76 秒，模块重放 77.19 秒。`.olean` 为 28,152 字节，对照模块为 16,896 字节。按每行增加 11,256 字节粗估，目标证书约 **1.23 PB**，平均每片约 131 GB。若只存两个 16 字节端点，原始坐标约 3.50 TB。 |
| 阶段三证明 | 用空零点列表分别生成 1、8、64 个证明叶节点，测得每增加一个叶节点及相应拼接约增加 1.97 KB。按 8,781,824 个叶节点外推，证明结构约 **17 GB**，不含零点证书。 |

存储采用十进制单位。编译产物只估算 `.olean`，另需为公共模块、`.ilean`、`.ir`、临时文件及重放留出空间。样例依赖证书内容及共享方式，不能据此确定所需磁盘上限。

[项目网站](https://hello094.site/)

---

## English

This project formalizes [Jan Büthe’s 0.94 bound](https://arxiv.org/abs/1511.02032) in Lean. For every real $11 < x \le 10^{19}$, the target is

$$
|\psi(x)-x| \le \frac{47}{50}\sqrt{x}, \qquad
\psi(x)=\sum_{p^k\le x}\log p
$$

where $p$ ranges over primes and $k$ over positive integers.

**The final theorem is written in source. Full verification is pending.** The [entry point](Verify/Certified.lean) has no outstanding proof parameters. At the measured sample rates, the current algorithm is beyond the capacity of a single machine. A failed zero or grid check blocks every theorem that depends on it.

### Proof strategy and status

| Part | Method | Verified so far | Still open |
|---|---|---|---|
| [Stage One](StageOne/Buthe/StageOne/LowBound.lean) | Accumulate rational bounds on logarithms at prime powers. Check the jumps and one-sided limits over $(11,10^7]$. | The earlier project marked this complete. The latest run checked the base example and 10 tasks each near the start, middle and end. | The latest run did not repeat all 25,000 tasks and the [Stage One audit](StageOne/Buthe/StageOne/Audit.lean). |
| [Low range of the full proof](StageThree/Psi094/Range34/Closed42.lean) | The full entry point uses a separate segmented sieve from 11 through $10^{10}$. | Earlier logs record successful compilation and replay of this range and the [17,905 zeros through height 16,384](StageThree/Psi094/EM/Complete16384.lean). | Neither complete dependency chain was rerun in the latest tests. |
| [Stage Two](StageTwo/windows/) | Find sign changes of Hardy’s $Z$ on heights $(16\,384,32\,200\,000\,000]$. Check signs, separation and both Turing bounds for a target of 109,451,924,791 zeros with multiplicity. | A one-zero Q80 example passed kernel checking and module replay. Earlier tests sampled guard phases for all 9,400 slices, signs at high ordinates and a low interval inside the target range. | No complete slice has been certified end to end under the current fixed settings. All 9,400 slices and their [assembly](StageTwo/Direct300/Verified.lean) remain pending. |
| [Stage Three](StageThree/Psi094/Final/Assemble.lean) | Split $(10^{10},10^{19}]$ into 12 bands with 8 shared zero prefixes. Apply upper and lower explicit formulas and 32-point interpolation in $\log x$, accounting for the static term, bracket widths and numerical errors. | Endpoint coverage for all 12 bands, reduced one-cell tests in each band, a five-cell join and rejection tests passed. | The [5,696,367,950,688 cells](StageThree/Grids/All.lean) have not been checked against the complete zero lists. The final build and full replay remain pending. |

Zero height and the variable $x$ are distinct. The [Lean search](StageTwo/Direct300/Kernel/Find.lean) uses $2^{20}$ scan cells per height unit, 512 fractional bits of working precision and adjacent Q80 endpoints for new certificates. When the Riemann–Siegel remainder leaves a sign unresolved, the checker uses [Euler–Maclaurin evaluation](StageTwo/Direct300/Kernel/Euler.lean). Lean generates candidates without an external zero table. The [oscillation checks](StageThree/Psi094/Final/Cells.lean) use step $2^{-38}$, trigonometric error at most $2^{-128}$ and outward rounding on a Q192 grid.

### Results and software used

- [Büthe’s paper](https://doi.org/10.1090/mcom/3264) gives the target bound. The [explicit formula bounds](Shared/Opt/Stage3BandlimitedMain.lean) use the approach of [Chirre and Helfgott](https://arxiv.org/abs/2512.15709) and the bandlimited approximants of Graham and Vaaler.
- The high-range explicit formula uses the [OAI declaration `riemannHypothesis`](Shared/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) through [OAIRHBridge](Shared/Opt/OAIRHBridge.lean). Full verification must replay this dependency as well.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) provides analysis and number theory. [zeta](https://github.com/smmercuri/zeta) supplies Hardy’s $Z$, remainder bounds and interval arithmetic. [PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd) and [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) supply analytic lemmas and supporting macros. See [Shared/NOTICE](Shared/NOTICE) and the [dependency lockfile](Verify/lake-manifest.json) for versions and attribution.

### Verification

Install Git, Elan and the pinned Lean toolchains. Running `lake build` at the repository root builds Stage One only, using Lean 4.36.0. For the full proof, use Lean 4.34.1 and start at the repository root.

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

[Certified.lean](Verify/Certified.lean) spells out the inequality. It checks that [StageThree.main](StageThree/Main.lean) and `Psi094.Verified.psi094` use only `propext`, `Classical.choice` and `Quot.sound`. The second command replays the target and its imports from an empty environment. Tests have covered representative build targets, positive and negative axiom checks, and individual module replays.

### Hardware, time and storage

Tests ran on Linux x86-64 with 16 Xeon Platinum 8269CY vCPUs, about 16 GiB RAM, a 120 GB disk and no swap. Each job had a 12 GiB limit. For samples, start with **16 GiB RAM, 40 GiB of free disk and one heavy Lean process at a time**. The zero example peaked at about 10.9 GiB RSS, including shared mappings. The dependency cache occupied about 7.7 GiB and the two Lean toolchains about 6.0 GiB together. Peak memory and minimum hardware for the full run are unknown.

| Work | Measurement | Serial extrapolation for the current implementation |
|---|---|---|
| Stage One integer checks | Three groups of 10 tasks starting at A00001, A12001 and A24991 took 13.98, 139.69 and 262.83 seconds. | Weighting the three samples equally gives about 96 hours for 25,000 tasks, plus assembly and replay. |
| Stage Two scan | One sign evaluation near the midpoint of each of four equal height bands averaged 10.14 seconds. | Including two 64-unit guards per slice gives about $3.38\times10^{16}$ scan cells. At that mean rate this is about $1.08\times10^{10}$ core-years, excluding bisection, fallback evaluation, kernel checks and replay. |
| Stage Three grid | Evaluating 4 cells with 32 synthetic zero brackets took 27.375 seconds in Lean. | Summing cell count times prefix length over all bands gives about $1.14\times10^{23}$ cell–bracket pairs. The sample rate implies about $7.7\times10^{14}$ core-years. Even at one nanosecond per pair this would take about 3.62 million core-years. |

These are order-of-magnitude estimates. One core-year means one CPU core running continuously for a year. The samples cannot predict full-scale scheduling, caching or retries. There is no reliable completion date for the full build and replay.

| Storage | Measurement or estimate |
|---|---|
| Source | 17,379 Lean files totaling about 333 MB, excluding Git history and dependencies. |
| Stage One batches | Subtracting the empty-module overhead and scaling from 30 tasks gives about 60 MB of integer-check `.olean` files. |
| Stage Two certificates | A one-zero example on $(14,15]$ took 90.76 seconds to compile and 77.19 seconds to replay. Its `.olean` was 28,152 bytes versus 16,896 bytes for the control. Scaling the 11,256-byte difference per row gives about **1.23 PB** for the target certificates, averaging 131 GB per slice. Two 16-byte endpoints alone would take about 3.50 TB in total. |
| Stage Three proofs | With empty zero lists, runs of 1, 8 and 64 proof leaves added about 1.97 KB per leaf including joins. Scaling to 8,781,824 leaves gives about **17 GB** of proof structure, excluding the zero certificates. |

Storage estimates use decimal units. The build estimates cover `.olean` files only. Shared modules, `.ilean`, `.ir`, temporary files and replay require additional space. Proof contents and sharing affect file sizes, so the figures do not bound peak disk usage.

[Project website](https://hello094.site/)
