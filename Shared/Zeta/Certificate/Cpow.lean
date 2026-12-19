/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.BinarySplit.Tactic.Enclosures
public meta import Enclosure.BinarySplit.Tactic.Enclosures

@[expose] public section

namespace BSN
open Enclosure
open Lean Meta

theorem sqrt_natCast_div_one (n : ℕ) :
    Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) / ((nat_lit 1 : ℕ) : ℝ)) := by
  rw [show ((nat_lit 1 : ℕ) : ℝ) = 1 from Nat.cast_one, div_one]

meta def mkSqrtNatNear (n D : ℕ) : MetaM RNear := do
  let base ← mkSqrtNear n 1 D
  let he := mkApp (mkConst ``sqrt_natCast_div_one) (natLitShared n)
  ofEqNear (mkRealFn ``Real.sqrt (mkNatCastR n)) he base

meta def mkCpowIntCNear (n : ℕ) (m2 tnum : ℤ) (tden D : ℕ) : MetaM CNear := do
  let magNear ← if m2 ≥ 0 then mkSqrtNear (n ^ m2.toNat) 1 D
                else mkInvImageNear (← mkSqrtNatNear (n ^ (-m2).toNat) D) D
  let logN ← mkLogNearOf n 1 D D
  let tlogN ← mulNear (← mkConstNear tnum.natAbs tden) logN
  let cosT ← mkCosImageNear tlogN D
  let sinT0 ← mkSinImageNear tlogN D
  let sinT ← if tnum < 0 then negNear sinT0 else pure sinT0
  let reN ← mulNear magNear cosT
  let imN ← mulNear magNear sinT
  return { re := reN, im := imN }

end BSN
