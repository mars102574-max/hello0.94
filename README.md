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

Each slice [generates candidates in Lean](StageTwo/Direct300/Kernel/Compile.lean) on a 300-bit fixed-point grid. The kernel checks bracket signs and both Turing bounds. No external zero table or Python evaluator is used. [FirstUnit](StageTwo/Direct300/FirstUnit.lean) isolates the first height unit using wider brackets for counting. The [earlier release](https://github.com/mars102574-max/hello0.94/releases/tag/direct300-v1.0.0) retains the original runtime packages.

[StageThree.main](StageThree/Main.lean) states the bound on $(11,10^{19}]$ without input hypotheses. It requires all 9,400 slice proofs and all 712,045,993,836 grid cells to pass. A complete build has not been verified.

[Jan Büthe, *An analytic method for bounding ψ(x)*](https://doi.org/10.1090/mcom/3264) · [Project website](https://hello094.site/)
