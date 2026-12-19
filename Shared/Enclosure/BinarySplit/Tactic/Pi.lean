/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.BinarySplit.Functions.Pi
public import Enclosure.BinarySplit.Tactic.Arctan
public import Enclosure.BinarySplit.Tactic.Engine

@[expose] public section

namespace BSN
open Enclosure

open Lean Elab Term Meta in
meta def mkPiProof (E : ℕ) : MetaM (ℕ × ℕ × Expr) := do
  let D := 20 * E
  let (h₁, neg₁, c₁, Q) ← mkArctanPos 1 5 D
  let (h₂, neg₂, c₂, _) ← mkArctanPos 1 239 D
  if neg₁ || neg₂ then throwError "mkPiProof: unexpected negative arctan centre"
  let a₁ ← mkBoundAux (mkIsNearTy (mkRealFn ``Real.arctan (mkCastDivR 1 5)) false c₁ Q 1 D) h₁
  let a₂ ← mkBoundAux (mkIsNearTy (mkRealFn ``Real.arctan (mkCastDivR 1 239)) false c₂ Q 1 D) h₂
  let P := 16 * c₁ - 4 * c₂
  let app := mkAppN (mkConst ``pi_combine)
    #[natLitShared c₁, natLitShared c₂, natLitShared Q, natLitShared D, natLitShared E,
      natLitShared P,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, a₁, a₂]
  return (P, Q, app)

open Lean Elab Term Meta in
meta def mkArctanFactorVal (v D : ℕ) : MetaM (Bool × ℕ × ℕ) := do
  let (m, Q, _, _, _) ← arctanCore 1 v D
  return (decide (m < 0), m.natAbs, Q)

open Lean Elab Term Meta in
meta def piVal (E : ℕ) : MetaM (ℕ × ℕ) := do
  if let some r := (← piValCache.get)[E]? then
    return r
  let D := 20 * E
  let (_, c₁, Q) ← mkArctanFactorVal 5 D
  let (_, c₂, _) ← mkArctanFactorVal 239 D
  let r := (16 * c₁ - 4 * c₂, Q)
  piValCache.modify (·.insert E r)
  return r

open Lean Elab Term Meta in
elab "pi_approx% " En:num : term => do
  let (P, Q) ← piVal En.getNat
  mkNatDyadic P Q

open Lean Elab Term Meta in
elab "piNum% " En:num : term => do return natLitShared (← piVal En.getNat).1

open Lean Elab Term Meta in
elab "piDen% " En:num : term => do return natLitShared (← piVal En.getNat).2

open Lean Elab Term Meta in
elab "pi_near% " En:num : term => do
  let (_, _, pf) ← mkPiProof En.getNat
  return pf

theorem pi_near_15 :
    Real.IsNear Real.pi false (piNum% 1000000000000000) (piDen% 1000000000000000)
      (nat_lit 1) (nat_lit 1000000000000000) :=
  pi_near% 1000000000000000

theorem pi_near_50 :
    Real.IsNear Real.pi
      false (piNum% 100000000000000000000000000000000000000000000000000)
      (piDen% 100000000000000000000000000000000000000000000000000)
      (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000) :=
  pi_near% 100000000000000000000000000000000000000000000000000

open Lean Elab Term Meta in
meta def mkPiTier? (E : ℕ) (weaken : Bool := false) : MetaM (Option (ℕ × ℕ × ℕ × Expr)) :=
  mkConstTier? (mkConst ``Real.pi) ``pi_near_15 ``pi_near_50 piVal E weaken

end BSN
