/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.BinarySplit.Functions.Sqrt
public import Enclosure.BinarySplit.Tactic.Engine

@[expose] public section

namespace BSN

open Lean Elab Term Meta in
meta def mkSqrtEncl (N M D : ℕ) : MetaM (Expr × ℕ × ℕ × ℕ) := do
  let Q := dyadicDenom D
  let a := Nat.sqrt (N * Q ^ 2 / M)
  let b := a + 1
  let app := mkAppN (mkConst ``sqrt_enclosure)
    #[natLitShared N, natLitShared M, natLitShared a, natLitShared b, natLitShared Q,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue]
  return (app, a, b, Q)

end BSN
