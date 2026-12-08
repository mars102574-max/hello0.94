# What is 0.94?

This repository collects Lean 4 proofs of Jan Büthe’s explicit bound for the Chebyshev function. The full theorem states that for every real $x$ with $11 < x \le 10^{19}$,

$$
|\psi(x)-x| \le \frac{47}{50}\sqrt{x}.
$$

The formal proof published here covers $11 < x \le 10^7$. It uses Lean 4.36.0 and has no direct or transitive dependency on Mathlib or Batteries. [Stage One theorem](StageOne/Buthe/StageOne/LowBound.lean)

| Stage | Mathematical goal | Contents |
| --- | --- | --- |
| [One · Low-range bound](StageOne/) | Prove the inequality on $11 < x \le 10^7$. | Complete proof, including 25,000 computational slices in 25 batches, the real-interval argument, and audits. |
| [Two · Zeta zeros](StageTwo/windows/) | Locate the zeros in each height window and account for every zero with its multiplicity. | Awaiting upload. |
| [Three · High-range bound](StageThree/) | Use certified zeros, the explicit formula, and interpolation to prove the inequality on $10^7 < x \le 10^{19}$. | Awaiting upload. |

Jan Büthe published the original result in *An analytic method for bounding* $\psi(x)$. [Paper](https://doi.org/10.1090/mcom/3264) · [Project website](https://hello094.site/)
