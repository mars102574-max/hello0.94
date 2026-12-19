# What is 0.94?

Jan Büthe proved that for every real $x$ with $11 < x \le 10^{19}$, the Chebyshev function satisfies

$$
|\psi(x)-x| \le 0.94\sqrt{x}.
$$

| Stage | Goal | Status |
| --- | --- | --- |
| [One](StageOne/) | Prove the bound for $11 < x \le 10^7$. | Complete in Lean 4.36.0 without Mathlib or Batteries. |
| [Two](StageTwo/) | Certify the locations and multiplicities of the zeta zeros in each height window. | [9,400 Lean slices](StageTwo/windows/) and [assembly](StageTwo/Direct300/Assembly.lean) available. Full zero certificates are pending. |
| [Three](StageThree/) | Prove the bound for $10^7 < x \le 10^{19}$. | [Lean reduction](StageThree/StageThree.lean) available. The zero certificates and the [twelve grid checks](StageThree/Psi094/Final/Checks.lean) are pending. |

Stages Two and Three use Lean 4.34.1, [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) and the [shared proof library](https://github.com/mars102574-max/hello0.94/releases/download/direct300-v1.0.0/00-Direct300.zip). The two source roots and the library share one Lean module tree. The [Direct300 release](https://github.com/mars102574-max/hello0.94/releases/tag/direct300-v1.0.0) retains the executable search packages.

[Jan Büthe, *An analytic method for bounding ψ(x)*](https://doi.org/10.1090/mcom/3264) · [Project website](https://hello094.site/)
