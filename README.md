# What is 0.94?

This repository collects Lean 4 proofs of Jan Büthe’s explicit bound for the Chebyshev function. The full theorem states that for every real $x$ with $11 < x \le 10^{19}$,

$$
|\psi(x)-x| \le \frac{47}{50}\sqrt{x}.
$$

The formal proof published here covers $11 < x \le 10^7$. It uses Lean 4.36.0 and has no direct or transitive dependency on Mathlib or Batteries. [Stage One theorem](StageOne/Buthe/StageOne/LowBound.lean)

| Stage | Mathematical goal | Contents |
| --- | --- | --- |
| [One · Low-range bound](StageOne/) | Prove the inequality on $11 < x \le 10^7$. | Complete proof, including 25,000 computational slices in 25 batches, the real-interval argument, and audits. |
| [Two · Zeta zeros](StageTwo/windows/) | Locate the zeros in each height window and account for every zero with its multiplicity. | Directories reserved for 100,000 slices. No slice proofs have been published here. |
| [Three · High-range bound](StageThree/) | Use certified zeros, the explicit formula, and interpolation to prove the inequality on $10^7 < x \le 10^{19}$. | Directory reserved for future proofs. |

## Verify Stage One

The final declaration is `Buthe.StageOne.psi_bound_11_10000000`. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The integer endpoint theorem has an empty axiom list. All 102 Lean source files have SHA-256 checksums. [Source index and build instructions](StageOne/README.md)

## Find a Stage Two slice

Slice IDs run from `2A-000001` through `2A-100000`. The first directory level groups 10,000 consecutive IDs. Each directory at the next level holds 100. Both endpoints in a directory name are inclusive.

| Slice IDs | Directory |
| --- | --- |
| `2A-000001` through `2A-000100` | [000001–010000 / 000001–000100](StageTwo/windows/000001-010000/000001-000100/) |
| `2A-010001` through `2A-010100` | [010001–020000 / 010001–010100](StageTwo/windows/010001-020000/010001-010100/) |
| `2A-099901` through `2A-100000` | [090001–100000 / 099901–100000](StageTwo/windows/090001-100000/099901-100000/) |

The numbers in the paths refer to slice IDs. Mathematical height bounds come from the partition. Empty `.gitkeep` files make the reserved directories visible on GitHub.

Jan Büthe published the original result in *An analytic method for bounding* $\psi(x)$. [Paper](https://doi.org/10.1090/mcom/3264) · [Project website](https://hello094.site/)
