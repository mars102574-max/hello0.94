# Stage One · The low-range bound

The theorem `Buthe.StageOne.psi_bound_11_10000000` covers every real $x$ with $11 < x \le 10^7$. Lean represents the coefficient as the exact rational $47/50$. [Final theorem](Buthe/StageOne/LowBound.lean)

| Source | Role |
| --- | --- |
| [First batch](BatchA00001A01000.lean) through [last batch](BatchA24001A25000.lean) | Each file contains 1,000 named computational slice theorems, covering `A00001` through `A25000`. |
| [ScanAssembly.lean](ScanAssembly.lean) and [StageOneIntegerRoot.lean](StageOneIntegerRoot.lean) | The 25 `JoinBatch*.lean` modules connect consecutive accumulator states and establish both endpoint checks at every integer. |
| [PrimePowers.lean](Buthe/StageOne/PrimePowers.lean) and [Chebyshev.lean](Buthe/StageOne/Chebyshev.lean) | Prove the prime-power test correct and show that the fixed-point accumulator encloses the Chebyshev function. |
| [RealBounds.lean](Buthe/StageOne/RealBounds.lean) and [LowBound.lean](Buthe/StageOne/LowBound.lean) | Extend the integer endpoint result to every real in the interval, including the right endpoint. |
| [Batch audits](audit/), [axiom audit](Buthe/StageOne/Audit.lean), and [boundary tests](Buthe/StageOne/BoundaryTests.lean) | Check slice declarations, final theorem types, axiom dependencies, and edge cases. |

There are 74 Lean sources in the final theorem’s project dependency graph, including the theorem itself, and 28 additional audit and test sources. The 14 files in [Buthe/StageTwo](Buthe/StageTwo/) supply rational arithmetic, series, and real-number definitions used by Stage One. Their original module names are preserved by the imports. The [Stage Two archive](../StageTwo/windows/) at the repository root is reserved for zero certificates.

## Reproduce the checks

To verify all 102 source files, run `sha256sum -c SHA256SUMS` from this directory. To build the final theorem from source with Elan and Lean 4.36.0, run the following commands from the **repository root**.

```sh
lake build +Buthe.StageOne.LowBound:olean
lake env lean StageOne/Buthe/StageOne/Audit.lean
lake env lean StageOne/Buthe/StageOne/BoundaryTests.lean
```

A clean source build recomputes all 25 integer batches. The final theorem uses the project’s real-number representation by nested rational intervals. Its reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. The integer root `Hello094.StageOneResult.integerEndpoints` uses no axioms.

## Source provenance

| Original archive | SHA-256 |
| --- | --- |
| Integer slices, joins, and audits | `b77f83b843c8638ffe3bcdcb01e5c4cc5f10b7419ebd540c806ad9f643feab83` |
| Real-interval proof and support modules | `bac47debd5b45b9c60f3cdc543c326b117eee310338660993b383c85c2ec6bf9` |

The published sources preserve the archived declarations. One comment in [Psi_Slice_Test_01.lean](Psi_Slice_Test_01.lean) was translated into English. The archived file’s SHA-256 is `068e49e9735e92a2344c3d11131e04ea6659d558e8abd6e89617b22cbeea3b9b`. The [checksum list](SHA256SUMS) records the published bytes.
