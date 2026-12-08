# Stage One · The low-range bound

For every real $x$ with $11 < x \le 10^7$, the formal proof gives $|\psi(x)-x| \le (47/50)\sqrt{x}$. [Final theorem](Buthe/StageOne/LowBound.lean)

The 25 batches cover slices [A00001](BatchA00001A01000.lean) through [A25000](BatchA24001A25000.lean). [Integer endpoint theorem](StageOneIntegerRoot.lean)

Build from the repository root with Lean 4.36.0.

```sh
lake build +Buthe.StageOne.LowBound:olean
```
