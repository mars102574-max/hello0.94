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

## Checking the full statement

The root Lake target builds Stage One. The [verification project](Verify/) uses Lean 4.34.1 and pinned Mathlib dependencies. Its source roots are [Shared](Shared/), [StageTwo](StageTwo/) and [StageThree](StageThree/). Start in the repository root with the pinned toolchain available through Elan.

```sh
cd Verify
lake build Certified && lake env leanchecker --fresh Certified
```

[Certified.lean](Verify/Certified.lean) states the inequality directly for every real $11 < x \le 10^{19}$, using $47/50$. It checks [StageThree.main](StageThree/Main.lean) and the final theorem `Psi094.Verified.psi094` for axioms outside `propext`, `Classical.choice` and `Quot.sound`. Fresh replay checks the target and its imported declarations. **The complete build and replay have not been verified.**

Each slice uses a [fixed Lean search](StageTwo/Direct300/Kernel/Find.lean) with $2^{20}$ scan cells per height unit, 512 fractional bits of working precision and brackets of width $2^{-80}$. The log grid has step $2^{-38}$. All 9,400 slice proofs and all 5,696,367,950,688 grid checks must pass. A missing zero, unresolved sign or failed error bound stops the proof.

[Jan Büthe, *An analytic method for bounding ψ(x)*](https://doi.org/10.1090/mcom/3264) · [Project website](https://hello094.site/)
