# What is 0.94?

Jan Büthe proved that for every real $x$ with $11 < x \le 10^{19}$, the Chebyshev function satisfies

$$
|\psi(x)-x| \le 0.94\sqrt{x}.
$$

| Stage | Goal | Status |
| --- | --- | --- |
| [One](StageOne/) | Prove the bound for $11 < x \le 10^7$. | Complete in Lean 4.36.0 without Mathlib or Batteries. |
| [Two](StageTwo/) | Certify the locations and multiplicities of the zeta zeros in each height window. | [9,400 Lean proof generators](StageTwo/windows/) with [assembly code](StageTwo/Direct300/Verified.lean). Full runs pending. |
| [Three](StageThree/) | Prove the bound for $10^7 < x \le 10^{19}$. | [Final theorem source](StageThree/Main.lean) and [twelve grid jobs](StageThree/Grids/All.lean) available. Full runs pending. |

The root Lake target builds Stage One only. Stages Two and Three use Lean 4.34.1, [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) and the [shared proof library](https://github.com/mars102574-max/hello0.94/releases/download/direct300-v1.0.0/00-Direct300.zip). The two source roots and the library share one Lean module tree.

The 9,400 slices use a [fixed Lean search](StageTwo/Direct300/Kernel/Find.lean). Each height unit has $2^{20}$ scan cells. The working grid for zero evaluation has 512 fractional bits. Every accepted bracket has width $2^{-80}$, including those in the counting buffers. Lean checks the signs, ordering and both Turing bounds. [FirstUnit](StageTwo/Direct300/FirstUnit.lean) uses the same settings. The Direct300 module name is retained for compatibility. Rebuild the slice results before using the new denominator. The [older runtime packages](https://github.com/mars102574-max/hello0.94/releases/tag/direct300-v1.0.0) belong to the earlier search.

[StageThree.main](StageThree/Main.lean) states the bound on $(11,10^{19}]$ without input hypotheses. The log grid has step $2^{-38}$ and 5,696,367,950,688 cells. Each signed check uses [32 sample enclosures](StageThree/Psi094/Final/Cells.lean), a trigonometric error limit of $2^{-128}$, Q192 rounding and a [step-dependent interpolation bound](StageThree/Psi094/Final/Mesh.lean). A complete build has not been verified.

[Jan Büthe, *An analytic method for bounding ψ(x)*](https://doi.org/10.1090/mcom/3264) · [Project website](https://hello094.site/)
