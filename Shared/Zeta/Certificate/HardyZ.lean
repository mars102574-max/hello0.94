/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.BinarySplit.Tactic.Enclosures
public import Zeta.Certificate.Cpow

@[expose] public section

namespace BSN
open Enclosure

open Lean Meta

initialize zetaNamedCache :
    IO.Ref (Std.HashMap (ℕ × ℕ × ℕ × ℕ × ℕ) (Expr × Expr × Expr × RNear × RNear)) ←
  IO.mkRef ∅

initialize hardyZNamedCache : IO.Ref (Std.HashMap (ℕ × ℕ × ℕ × ℕ × ℕ) (Expr × RNear)) ←
  IO.mkRef ∅

initialize hardyZNamedCacheRS : IO.Ref (Std.HashMap (ℕ × ℕ × ℕ) (Expr × RNear)) ←
  IO.mkRef ∅

initialize hardyZNamedCacheRS₀ : IO.Ref (Std.HashMap (ℕ × ℕ × ℕ) (Expr × RNear)) ←
  IO.mkRef ∅

initialize invSqrtNatCache : IO.Ref (Std.HashMap (ℕ × ℕ) RNear) ← IO.mkRef ∅

initialize sealedConstCache : IO.Ref (Std.HashMap (String × ℕ) RNear) ← IO.mkRef ∅

initialize errBoundLoCacheRS : IO.Ref (Std.HashMap (ℕ × ℕ × ℕ × Bool) RNear) ← IO.mkRef ∅

end BSN
