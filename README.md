# What is 0.94?

Jan Büthe proved that for every real $x$ with $11 < x \le 10^{19}$, the Chebyshev function satisfies

$$
|\psi(x)-x| \le 0.94\sqrt{x}.
$$

| Stage | Goal | Status |
| --- | --- | --- |
| [One](StageOne/) | Prove the bound for $11 < x \le 10^7$. | Complete in Lean 4.36.0 without Mathlib or Batteries. |
| [Two](StageTwo/) | Certify the locations and multiplicities of the zeta zeros in each height window. | [9,400 Direct300 slices](StageTwo/windows/) available. Full verification is pending. |
| [Three](StageThree/) | Prove the bound for $10^7 < x \le 10^{19}$. | Awaiting upload. |

[Jan Büthe, *An analytic method for bounding ψ(x)*](https://doi.org/10.1090/mcom/3264) · [Project website](https://hello094.site/)
