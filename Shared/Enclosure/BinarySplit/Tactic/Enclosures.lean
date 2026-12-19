/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure
public import Enclosure.Complex
public import Enclosure.BinarySplit.Reduce.Log
public import Enclosure.BinarySplit.Tactic.Engine
public import Enclosure.BinarySplit.Tactic.Recognizer
public import Enclosure.BinarySplit.Tactic.Exp
public import Enclosure.BinarySplit.Tactic.Sin
public import Enclosure.BinarySplit.Tactic.Cos
public import Enclosure.BinarySplit.Tactic.Log
public import Enclosure.BinarySplit.Tactic.Log2
public import Enclosure.BinarySplit.Tactic.Sqrt
public import Enclosure.BinarySplit.Tactic.Pi
public import Enclosure.BinarySplit.Tactic.Reduce

@[expose] public section

namespace BSN
open Enclosure

open Lean Meta

meta def mkMulR (x y : Expr) : Expr :=
  mkAppN (mkConst ``HMul.hMul [.zero, .zero, .zero])
    #[realTyE, realTyE, realTyE,
      mkApp2 (mkConst ``instHMul [.zero]) realTyE (mkConst ``Real.instMul),
      x, y]

meta def mkAddR (x y : Expr) : Expr :=
  mkAppN (mkConst ``HAdd.hAdd [.zero, .zero, .zero])
    #[realTyE, realTyE, realTyE,
      mkApp2 (mkConst ``instHAdd [.zero]) realTyE (mkConst ``Real.instAdd),
      x, y]

meta def mkSubR (x y : Expr) : Expr :=
  mkAppN (mkConst ``HSub.hSub [.zero, .zero, .zero])
    #[realTyE, realTyE, realTyE,
      mkApp2 (mkConst ``instHSub [.zero]) realTyE (mkConst ``Real.instSub),
      x, y]

meta def mkPiE : Expr := mkConst ``Real.pi

meta def mkInvR (x : Expr) : Expr :=
    mkApp3 (mkConst ``Inv.inv [.zero]) realTyE (mkConst ``Real.instInv) x

meta def mkFinsetIcoSumE (f : Expr) (a b : ℕ) : Expr :=
  mkAppN (mkConst ``Finset.sum [.zero, .zero])
    #[mkConst ``Nat, realTyE, mkConst ``Real.instAddCommMonoid,
      mkAppN (mkConst ``Finset.Ico [.zero])
        #[mkConst ``Nat, mkConst ``Nat.instPreorder, mkConst ``Nat.instLocallyFiniteOrder,
          natLitShared a, natLitShared b],
      f]

meta def mkFinsetRangeSumE (f : Expr) (n : ℕ) : Expr :=
  mkAppN (mkConst ``Finset.sum [.zero, .zero])
    #[mkConst ``Nat, realTyE, mkConst ``Real.instAddCommMonoid,
      mkApp (mkConst ``Finset.range) (natLitShared n), f]

meta def mkClogZE (p r q : ℕ) : Expr :=
  mkApp (mkConst ``Complex.log)
    (mkApp2 (mkConst ``Complex.mk) (mkSfracR false p q) (mkSfracR false r q))

structure RNear where
  proof : Expr
  x : Expr
  neg : Bool
  cn : ℕ
  cd : ℕ
  rn : ℕ
  rd : ℕ

structure CNear where
  re : RNear
  im : RNear

meta def mkRecentreNear (r : RNear) (cn' cd' rn' rd' : ℕ) : MetaM RNear := do
  let proof := mkAppN (mkConst ``Real.IsNear.recentre')
    #[r.x, toExpr r.neg, natLitShared r.cn, natLitShared r.cd, natLitShared r.rn, natLitShared r.rd,
      natLitShared cn', natLitShared cd', natLitShared rn', natLitShared rd',
      r.proof, reflBoolTrue]
  return { proof, x := r.x, neg := r.neg, cn := cn', cd := cd', rn := rn', rd := rd' }

meta def renorm (r : RNear) : MetaM RNear := do
  match renormFields? r.cn r.cd r.rn r.rd with
  | none => return r
  | some (cn', cd', rn', rd') => mkRecentreNear r cn' cd' rn' rd'

meta def argRecentreGuard : ℕ := 2

meta def recentreToBits (bits : ℕ) (r : RNear) : MetaM RNear := do
  let B := 2 ^ bits
  if r.cd ≤ B && r.rd ≤ B then return r
  let (cn', cd', rn', rd') := roundFieldsAt r.cn r.cd r.rn r.rd B
  mkRecentreNear r cn' cd' rn' rd'

meta def litNear (r : RNear) : MetaM RNear := do
  let gc := Nat.gcd r.cn r.cd
  let gr := Nat.gcd r.rn r.rd
  mkRecentreNear r (r.cn / gc) (r.cd / gc) (r.rn / gr) (r.rd / gr)

meta def ofEqNear (y he : Expr) (r : RNear) : MetaM RNear := do
  let proof := mkAppN (mkConst ``Real.IsNear.of_eq)
    #[y, r.x, toExpr r.neg, natLitShared r.cn, natLitShared r.cd,
      natLitShared r.rn, natLitShared r.rd, he, r.proof]
  return { r with proof, x := y }

meta def mkExpNear (u v D : ℕ) : MetaM RNear := do
  let (p, Q, _, _) ← expCore u v D
  let (proof, _, _, _, _, _) ← mkExpCert u v D (if v == 1 then 0 else 1)
  let x := mkRealFn ``Real.exp (if v == 1 then mkNatCastR u else mkCastDivR u v)
  return { proof, x, neg := false, cn := p, cd := Q, rn := 1, rd := D }

private meta def mkSignedCertNear (mkPos : ℕ → ℕ → ℕ → MetaM (Expr × Bool × ℕ × ℕ)) (resFn : Name)
    (u v D : ℕ) : MetaM RNear := do
  let (app, neg, cn, Q) ← mkPos u v D
  return { proof := app, x := mkApp (mkConst resFn) (mkCastDivR u v), neg, cn, cd := Q,
           rn := 1, rd := D }

private meta def mkImageNear (mkCert : ℕ → ℕ → ℕ → MetaM RNear) (negLemma imageLemma resFn : Name)
    (negFlips : Bool) (a : RNear) (D : ℕ) : MetaM RNear := do
  let a ← recentreToBits ((2 * D).log2 + argRecentreGuard) a
  let base ← mkCert a.cn a.cd D
  let cert ← do
    if a.neg then
      let proof := mkAppN (mkConst negLemma)
        #[natLitShared a.cn, natLitShared a.cd, toExpr base.neg, natLitShared base.cn,
          natLitShared base.cd,
          natLitShared base.rn, natLitShared base.rd, base.proof]
      let xNeg := mkRealFn resFn (mkNegCastDivR a.cn a.cd)
      let outNeg := if negFlips then !base.neg else base.neg
      pure { base with proof, x := xNeg, neg := outNeg }
    else pure base
  let hc := mkApp2 (mkConst (if a.neg then ``sfrac_true_div else ``sfrac_false_div))
    (natLitShared a.cn) (natLitShared a.cd)
  let proof := mkAppN (mkConst imageLemma)
    #[a.x, cert.x.appArg!,
      toExpr a.neg, natLitShared a.cn, natLitShared a.cd, natLitShared a.rn, natLitShared a.rd,
      toExpr cert.neg, natLitShared cert.cn, natLitShared cert.cd, natLitShared cert.rn,
      natLitShared cert.rd, a.proof, hc, cert.proof, reflBoolTrue, reflBoolTrue]
  litNear { proof, x := mkApp (mkConst resFn) a.x, neg := cert.neg, cn := cert.cn, cd := cert.cd,
            rn := cert.rn * a.rd + a.rn * cert.rd, rd := cert.rd * a.rd }

meta def mkSinNear (u v D : ℕ) : MetaM RNear := mkSignedCertNear mkSinPos ``Real.sin u v D

meta def mkSinNearAuto (u v D : ℕ) : MetaM RNear := do
  if u ≥ 2 * v && 0 < v then
    let (proof, neg, cn, Qd) ← mkTrigPosReduced false u v D
    return { proof, x := mkApp (mkConst ``Real.sin) (mkCastDivR u v), neg, cn, cd := Qd,
             rn := 1, rd := D }
  else mkSinNear u v D

meta def mkSinImageNear (a : RNear) (D : ℕ) : MetaM RNear :=
  mkImageNear mkSinNearAuto ``sin_neg_of_bound ``Real.IsNear.sin_image ``Real.sin true a D

meta def mkLogNear (n D : ℕ) : MetaM RNear := do
  let u := (n - 1) / 2
  let v := (n + 1) / 2
  let (app, p, Q) ← mkLogPos u v D
  let proof := mkAppN (mkConst ``log_nat_of_cert)
    #[natLitShared (v + u), natLitShared (v - u), natLitShared n, toExpr false, natLitShared p,
      natLitShared Q,
      natLitShared 1,
      natLitShared D, reflBoolTrue, reflBoolTrue, app]
  return { proof, x := mkRealFn ``Real.log (mkNatCastR n), neg := false, cn := p, cd := Q,
           rn := 1, rd := D }

meta def mkLogRatReduceNear (a b D E : ℕ) : MetaM RNear := do
  let k := Nat.log 2 (a / b)
  let pk := b * 2 ^ k
  let (hr, pr, Qr) ← mkLogPos (a - pk) (a + pk) D
  let (Euse, p2, Q2, h2) ← do
    match ← mkLog2Tier? E with
    | some r => pure r
    | none =>
      let (h2raw, p2, Q2) ← mkLogPos 1 3 E
      pure (E, p2, Q2,
            mkAppN (mkConst ``log_two_eq)
            #[natLitShared p2, natLitShared Q2, natLitShared E, h2raw])
  let proof := mkAppN (mkConst ``log_rat_reduce_isNear)
    #[natLitShared a, natLitShared b, natLitShared k, natLitShared (2 * a),
      natLitShared (b * 2 ^ (k + 1)),
      natLitShared pr, natLitShared Qr, natLitShared p2, natLitShared Q2,
      natLitShared D, natLitShared Euse, reflBoolTrue, reflBoolTrue, reflBoolTrue,
      reflBoolTrue, hr, h2, reflBoolTrue, reflBoolTrue,
      reflBoolTrue, reflBoolTrue]
  litNear { proof, x := mkRealFn ``Real.log (mkCastDivR a b), neg := false,
            cn := pr * Q2 + k * p2 * Qr, cd := Qr * Q2, rn := Euse + k * D, rd := D * Euse }

meta def mkCosNear (u v D : ℕ) : MetaM RNear := mkSignedCertNear mkCosPos ``Real.cos u v D

meta def mkCosNearAuto (u v D : ℕ) : MetaM RNear := do
  if u ≥ 2 * v && 0 < v then
    let (proof, neg, cn, Qd) ← mkTrigPosReduced true u v D
    return { proof, x := mkApp (mkConst ``Real.cos) (mkCastDivR u v), neg, cn, cd := Qd,
             rn := 1, rd := D }
  else mkCosNear u v D

meta def mkCosImageNear (a : RNear) (D : ℕ) : MetaM RNear :=
  mkImageNear mkCosNearAuto ``cos_neg_of_bound ``Real.IsNear.cos_image ``Real.cos false a D

meta def mkConstNear (cn cd : ℕ) : MetaM RNear := do
  let proof :=
      mkAppN (mkConst ``Real.IsNear.const) #[toExpr false, natLitShared cn, natLitShared cd]
  return { proof, x := mkSfracR false cn cd, neg := false, cn, cd, rn := 0, rd := 1 }

meta def mkRatConstNear (q : ℚ) : MetaM RNear := do
  let neg := decide (q < 0)
  let proof := mkAppN (mkConst ``Real.IsNear.const)
    #[toExpr neg, natLitShared q.num.natAbs, natLitShared q.den]
  renorm { proof, x := mkSfracR neg q.num.natAbs q.den, neg, cn := q.num.natAbs, cd := q.den,
           rn := 0, rd := 1 }

meta def mkSqrtNear (N M D : ℕ) : MetaM RNear := do
  if let some (p, xv, neg, cn, cd, rn, rd) := (← sqrtNearCache.get)[(N, M, D)]? then
    return { proof := p, x := xv, neg, cn, cd, rn, rd }
  let (encl, a, b, Q) ← mkSqrtEncl N M D
  let xv := mkRealFn ``Real.sqrt (mkCastDivR N M)
  let r ← litNear { proof := encl, x := xv, neg := false, cn := a + b, cd := 2 * Q, rn := b - a,
                    rd := 2 * Q }
  sqrtNearCache.modify (·.insert (N, M, D) (r.proof, r.x, r.neg, r.cn, r.cd, r.rn, r.rd))
  return r

meta def mkSqrtImageNear (S : RNear) (D : ℕ) : MetaM RNear := do
  if S.neg then throwError "mkSqrtImageNear: negative centre not supported"
  let cnrd := S.cn * S.rd
  let rncd := S.rn * S.cd
  if cnrd ≤ rncd then
    throwError "mkSqrtImageNear: the enclosure straddles zero (argument too close to 0); the \
      value cannot be separated from 0. Widen the bracket or increase precision"
  let Q := dyadicDenom D
  let Mden := S.cd * S.rd
  let Nlo := (cnrd - rncd) * Q ^ 2
  let Nhi := (cnrd + rncd) * Q ^ 2
  let a := Nat.sqrt (Nlo / Mden)
  let b := Nat.sqrt (Nhi / Mden) + 1
  let proof := mkAppN (mkConst ``Real.IsNear.sqrt_image)
    #[S.x, natLitShared S.cn, natLitShared S.cd, natLitShared S.rn, natLitShared S.rd,
      natLitShared a, natLitShared b, natLitShared Q, S.proof, reflBoolTrue, reflBoolTrue,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue]
  litNear { proof, x := mkRealFn ``Real.sqrt S.x, neg := false, cn := a + b, cd := 2 * Q,
            rn := b - a, rd := 2 * Q }

meta def negNear (a : RNear) : MetaM RNear := do
  let proof := mkAppN (mkConst ``Real.IsNear.neg)
    #[a.x, toExpr a.neg, natLitShared a.cn, natLitShared a.cd, natLitShared a.rn, natLitShared a.rd,
      a.proof]
  return { a with proof := proof, x := mkNegR a.x, neg := !a.neg }

meta def addCentreFields (a b : RNear) (sub : Bool) : Bool × ℕ :=
  let sx : ℤ := (if a.neg then -1 else 1) * a.cn * b.cd
  let sy : ℤ := (if b.neg then -1 else 1) * b.cn * a.cd
  let s := if sub then sx - sy else sx + sy
  (decide (s < 0), s.natAbs)

meta def addLikeFields (a b : RNear) (cn : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let cd := a.cd * b.cd
  let rn := a.rn * b.rd + b.rn * a.rd
  let rd := a.rd * b.rd
  let gc := Nat.gcd cn cd; let gr := Nat.gcd rn rd
  (cn / gc, cd / gc, rn / gr, rd / gr)

private meta def mkAddLike (thm : Name) (signed sub : Bool) (a b : RNear) (neg : Bool) (cn : ℕ) :
    MetaM RNear := do
  let (cn', cd', rn', rd') := addLikeFields a b cn
  let boolArgs : Array Expr := if signed then #[toExpr a.neg, toExpr b.neg, toExpr neg] else #[]
  let condArgs : Array Expr :=
    if signed then
      #[reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue,
        reflBoolTrue, reflBoolTrue, reflBoolTrue]
    else #[reflBoolTrue, reflBoolTrue]
  let proof := mkAppN (mkConst thm)
    (#[a.x, b.x] ++ boolArgs ++
    #[natLitShared a.cn, natLitShared a.cd, natLitShared a.rn, natLitShared a.rd,
      natLitShared b.cn, natLitShared b.cd, natLitShared b.rn, natLitShared b.rd,
      natLitShared cn, natLitShared cn', natLitShared cd', natLitShared rn', natLitShared rd',
      a.proof, b.proof] ++ condArgs)
  renorm { proof, x := if sub then mkSubR a.x b.x else mkAddR a.x b.x,
           neg, cn := cn', cd := cd', rn := rn', rd := rd' }

private meta def addLitVariant : Bool → Bool → Bool → Option Name
  | false, false, false => some ``Real.IsNear.addLit_ff
  | true,  true,  true  => some ``Real.IsNear.addLit_tt
  | false, true,  false => some ``Real.IsNear.addLit_ft_p
  | false, true,  true  => some ``Real.IsNear.addLit_ft_n
  | true,  false, false => some ``Real.IsNear.addLit_tf_p
  | true,  false, true  => some ``Real.IsNear.addLit_tf_n
  | _,     _,     _     => none

private meta def subLitVariant : Bool → Bool → Bool → Option Name
  | false, false, false => some ``Real.IsNear.subLit_ff_p
  | false, false, true  => some ``Real.IsNear.subLit_ff_n
  | false, true,  false => some ``Real.IsNear.subLit_ft
  | true,  false, true  => some ``Real.IsNear.subLit_tf
  | true,  true,  false => some ``Real.IsNear.subLit_tt_p
  | true,  true,  true  => some ``Real.IsNear.subLit_tt_n
  | _,     _,     _     => none

meta def addNear (a b : RNear) : MetaM RNear := do
  let (neg, cn) := addCentreFields a b false
  match addLitVariant a.neg b.neg neg with
  | some thm => mkAddLike thm false false a b neg cn
  | none => mkAddLike ``Real.IsNear.addLit true false a b neg cn

meta def subNear (a b : RNear) : MetaM RNear := do
  let (neg, cn) := addCentreFields a b true
  match subLitVariant a.neg b.neg neg with
  | some thm => mkAddLike thm false true a b neg cn
  | none => mkAddLike ``Real.IsNear.subLit true true a b neg cn

private meta def mulLitVariant : Bool → Bool → Name
  | false, false => ``Real.IsNear.mulLit_ff
  | false, true  => ``Real.IsNear.mulLit_ft
  | true,  false => ``Real.IsNear.mulLit_tf
  | true,  true  => ``Real.IsNear.mulLit_tt

meta def mulNearRaw (a b : RNear) : MetaM RNear := do
  let cn := a.cn * b.cn; let cd := a.cd * b.cd
  let rn := a.cn * b.rn * b.cd * a.rd + b.cn * a.rn * a.cd * b.rd + a.rn * b.rn * a.cd * b.cd
  let rd := a.cd * b.cd * a.rd * b.rd
  let gc := Nat.gcd cn cd; let gr := Nat.gcd rn rd
  let cn' := cn / gc; let cd' := cd / gc; let rn' := rn / gr; let rd' := rd / gr
  let proof := mkAppN (mkConst (mulLitVariant a.neg b.neg))
    #[a.x, b.x,
      natLitShared a.cn, natLitShared a.cd, natLitShared a.rn, natLitShared a.rd,
      natLitShared b.cn, natLitShared b.cd, natLitShared b.rn, natLitShared b.rd,
      natLitShared cn', natLitShared cd', natLitShared rn', natLitShared rd',
      a.proof, b.proof, reflBoolTrue]
  return { proof, x := mkMulR a.x b.x, neg := a.neg ^^ b.neg, cn := cn', cd := cd',
           rn := rn', rd := rd' }

meta def mulNear (a b : RNear) : MetaM RNear := do
  renorm (← mulNearRaw a b)

meta def cAbsNear (z : CNear) (D : ℕ) : MetaM RNear := do
  let re2 ← mulNear z.re z.re
  let im2 ← mulNear z.im z.im
  let s ← addNear re2 im2
  mkSqrtImageNear s D

meta def cmulNear (z w : CNear) : MetaM CNear := do
  let rr ← mulNear z.re w.re
  let ii ← mulNear z.im w.im
  let ri ← mulNear z.re w.im
  let ir ← mulNear z.im w.re
  return { re := ← subNear rr ii, im := ← addNear ri ir }

meta partial def mkFinsetIcoSumNear (encl : ℕ
      → MetaM RNear) (f : Expr) (a b : ℕ) : MetaM RNear := do
  if a ≥ b then
    let proof := mkAppN (mkConst ``Real.IsNear.sum_Ico_empty)
      #[f, natLitShared a, natLitShared b, reflBoolTrue]
    return { proof, x := mkFinsetIcoSumE f a b, neg := false, cn := 0, cd := 1, rn := 0, rd := 1 }
  else if a + 1 == b then
    let term ← encl a
    let he :=
        mkAppN (mkConst ``sum_Ico_width_one_real) #[f, natLitShared a, natLitShared b, reflBoolTrue]
    ofEqNear (mkFinsetIcoSumE f a b) he term
  else
    let m := (a + b) / 2
    let hl ← mkFinsetIcoSumNear encl f a m
    let hr ← mkFinsetIcoSumNear encl f m b
    let hsum ← addNear hl hr
    let he := mkAppN (mkConst ``sum_Ico_consec_real)
      #[f, natLitShared a, natLitShared m, natLitShared b, reflBoolTrue, reflBoolTrue]
    ofEqNear (mkFinsetIcoSumE f a b) he hsum

inductive FinsetShape where
  | range (n : ℕ)
  | ico (a b : ℕ)
  deriving Repr

meta def mkFinsetSumNear (encl : ℕ → MetaM RNear) (f : Expr) : FinsetShape → MetaM RNear
  | .ico a b => mkFinsetIcoSumNear encl f a b
  | .range n => do
    let r ← mkFinsetIcoSumNear encl f 0 n
    let he := mkAppN (mkConst ``sum_range_eq_Ico_real) #[f, natLitShared n]
    ofEqNear (mkFinsetRangeSumE f n) he r

meta def mkLogRatNear (a b D E : ℕ) : MetaM RNear := do
  if let some (p, xv, neg, cn, cd, rn, rd) := (← logNearCache.get)[(a, b, D, E)]? then
    return { proof := p, x := xv, neg, cn, cd, rn, rd }
  let r ← do
    if Nat.ble (2 * (a - b) ^ 2) ((a + b) ^ 2) then
      let (proof, p, Q) ← mkLogFracPos a b D
      pure { proof, x := mkRealFn ``Real.log (mkCastDivR a b), neg := false,
             cn := p, cd := Q, rn := 1, rd := D }
    else
      mkLogRatReduceNear a b D E
  logNearCache.modify (·.insert (a, b, D, E) (r.proof, r.x, r.neg, r.cn, r.cd, r.rn, r.rd))
  return r

meta def mkLogNearOf (pn pd D E : ℕ) : MetaM RNear := do
  if pn ≥ pd then
    let base ← mkLogRatNear pn pd D E
    let proof := mkAppN (mkConst ``isNear_log_sfrac)
      #[natLitShared pn, natLitShared pd, natLitShared base.cn, natLitShared base.cd,
        natLitShared base.rn,
        natLitShared base.rd, toExpr base.neg, base.proof]
    return { base with proof, x := mkRealFn ``Real.log (mkSfracR false pn pd) }
  else
    let recipCert ← mkLogRatNear pd pn D E
    let Q := mkCastDivR pd pn
    let Psfrac := mkSfracR false pn pd
    let hPQ := mkApp2 (mkConst ``sfrac_recip) (natLitShared pn) (natLitShared pd)
    let proof := mkAppN (mkConst ``isNear_log_inv)
      #[Psfrac, Q, natLitShared recipCert.cn, natLitShared recipCert.cd, natLitShared recipCert.rn,
        natLitShared recipCert.rd, hPQ, recipCert.proof]
    return { recipCert with proof, neg := true, x := mkRealFn ``Real.log Psfrac }

meta partial def mkLogNearFit (pn pd : ℕ) (fits refuted : RNear
      → Bool) (k fuel : ℕ) : MetaM RNear := do
  let c ← mkLogNearOf pn pd (2 ^ k) (2 ^ k)
  if fits c then return c
  else if fuel == 0 then
    if refuted c then throwError "log_check: the claim is false"
    else throwError
      "log_check: cannot resolve the claim at precision 1/2^{k}; it is marginal\
      \n(the target sits within the enclosure's margin of the true value; state the target to\
      \nmore digits, or use a larger eps)"
  else mkLogNearFit pn pd fits refuted (k + 6) (fuel - 1)

open Lean Elab Tactic Term Meta in
elab "log_check" : tactic => do
  let ty ← (← getMainGoal).getType
  let_expr LT.lt _ _ lhs epsE := ty
    | throwError "log_check: goal must be `|Real.log p - x| < eps`"
  let_expr HSub.hSub _ _ _ _ e xE := lhs.appArg!
    | throwError "log_check: expected `|Real.log p - x|`"
  let_expr Real.log pE := e | throwError "log_check: expected `Real.log _`"
  let (pneg, pn, pd, ppf) ← recognizeRat pE
  if pneg then throwError "log_check: the argument p must be positive"
  let (xneg, xn, xd, xpf) ← recognizeRat xE
  let (eneg, en, ed, epf) ← recognizeRat epsE
  if eneg then throwError "log_check: eps must be positive"
  let xp := if xneg then 0 else xn
  let xm := if xneg then xn else 0
  let fits : RNear → Bool := fun c =>
    let cp := if c.neg then 0 else c.cn
    let cm := if c.neg then c.cn else 0
    let cd := c.cd; let rn := c.rn; let rd := c.rd
    Nat.blt (xp * (ed * cd * rd) + cm * (xd * ed * rd) + rn * (cd * xd * ed))
            (cp * (xd * ed * rd) + xm * (ed * cd * rd) + en * (xd * cd * rd)) &&
    Nat.blt (cp * (xd * ed * rd) + xm * (ed * cd * rd) + rn * (cd * xd * ed))
            (xp * (ed * cd * rd) + cm * (xd * ed * rd) + en * (xd * cd * rd))
  let refuted : RNear → Bool := fun c =>
    let cp := if c.neg then 0 else c.cn
    let cm := if c.neg then c.cn else 0
    let cd := c.cd; let rn := c.rn; let rd := c.rd
    Nat.ble (cm*(rd*xd*ed) + rn*(cd*xd*ed) + xp*(cd*rd*ed) + en*(cd*rd*xd))
            (cp*(rd*xd*ed) + xm*(cd*rd*ed)) ||
    Nat.ble (cp*(rd*xd*ed) + rn*(cd*xd*ed) + xm*(cd*rd*ed) + en*(cd*rd*xd))
            (xp*(cd*rd*ed) + cm*(rd*xd*ed))
  let cert0 ← mkLogNearFit pn pd fits refuted (Nat.log2 (ed / en + 1) + 3) 5
  let cneg := cert0.neg
  let cn := cert0.cn; let cd := cert0.cd; let rn := cert0.rn; let rd := cert0.rd
  let cert := mkAppN (mkConst ``isNear_log_arg)
    #[pE, natLitShared pn, natLitShared pd, natLitShared cn, natLitShared cd, natLitShared rn,
      natLitShared rd,
      toExpr cneg, ppf, cert0.proof]
  let pf := mkAppN (mkConst ``log_verify_gen)
    #[pE, xE, epsE, toExpr cneg, toExpr xneg, natLitShared cn, natLitShared cd, natLitShared rn,
      natLitShared rd,
      natLitShared xn, natLitShared xd, natLitShared en, natLitShared ed, cert, xpf, epf,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue]
  liftMetaFinishingTactic (·.assign pf)

meta def mkPiNear (D : ℕ) : MetaM RNear := do
  let (E, P, Q, proof) ← match ← mkPiTier? D with
    | some r => pure r
    | none => do
      let (P, Q, pf) ← mkPiProof D
      pure (D, P, Q, pf)
  return { proof, x := mkPiE, neg := false, cn := P, cd := Q, rn := 1, rd := E }

meta def mkInvImageNear (S : RNear) (D : ℕ) : MetaM RNear := do
  if S.neg then throwError "mkInvImageNear: negative centre not supported"
  unless S.rn * S.cd < S.cn * S.rd do
    throwError "mkInvImageNear: the enclosure must be strictly positive"
  let Q := dyadicDenom D
  let den := S.cd * S.rd
  let lon := S.cn * S.rd - S.rn * S.cd
  let hin := S.cn * S.rd + S.rn * S.cd
  let a := (Q * den) / hin
  let b := (Q * den + lon - 1) / lon
  let proof := mkAppN (mkConst ``Real.IsNear.inv_image)
    #[S.x, natLitShared S.cn, natLitShared S.cd, natLitShared S.rn, natLitShared S.rd,
      natLitShared a, natLitShared b, natLitShared Q, S.proof, reflBoolTrue, reflBoolTrue,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue]
  litNear { proof, x := mkInvR S.x, neg := false, cn := a + b, cd := 2 * Q, rn := b - a,
            rd := 2 * Q }

meta def mkLogImageNear (S : RNear) (D : ℕ) : MetaM RNear := do
  if S.neg then throwError "mkLogImageNear: negative centre not supported"
  unless S.rn * S.cd < S.cn * S.rd do
    throwError "mkLogImageNear: the enclosure must be strictly positive"
  let den := S.cd * S.rd
  let lon := S.cn * S.rd - S.rn * S.cd
  let hin := S.cn * S.rd + S.rn * S.cd
  let g1 := Nat.gcd lon den
  let L1 := lon / g1
  let K1 := den / g1
  let g2 := Nat.gcd hin den
  let L2 := hin / g2
  let K2 := den / g2
  let h1 ← mkLogNearOf L1 K1 (2 * D) (2 * D)
  let h2 ← mkLogNearOf L2 K2 (2 * D) (2 * D)
  let q1 : ℚ := (if h1.neg then -1 else 1) * (h1.cn : ℚ) / h1.cd - (h1.rn : ℚ) / h1.rd
  let q2 : ℚ := (if h2.neg then -1 else 1) * (h2.cn : ℚ) / h2.cd + (h2.rn : ℚ) / h2.rd
  let Q := dyadicDenom D
  let cZ : ℤ := ((q1 + q2) / 2 * Q).floor
  let nR := decide (cZ < 0)
  let cnR := cZ.natAbs
  let cQ : ℚ := (cZ : ℚ) / (Q : ℚ)
  let rnR := ((max (cQ - q1) (q2 - cQ)) * Q).ceil.toNat
  let variant : Option Name := match h1.neg, h2.neg, nR with
    | false, false, false => some ``isNear_log_image_fff
    | true,  true,  true  => some ``isNear_log_image_ttt
    | true,  false, false => some ``isNear_log_image_tff
    | true,  false, true  => some ``isNear_log_image_tft
    | _,     _,     _     => none
  let boolArgs : Array Expr := if variant.isSome then #[]
    else #[toExpr h1.neg, toExpr h2.neg, toExpr nR]
  let proof := mkAppN (mkConst (variant.getD ``isNear_log_image))
    (#[S.x] ++ boolArgs ++
    #[natLitShared S.cn, natLitShared S.cd, natLitShared S.rn, natLitShared S.rd,
      natLitShared L1, natLitShared K1, natLitShared L2, natLitShared K2,
      natLitShared h1.cn, natLitShared h1.cd, natLitShared h1.rn, natLitShared h1.rd,
      natLitShared h2.cn, natLitShared h2.cd, natLitShared h2.rn, natLitShared h2.rd,
      natLitShared cnR, natLitShared Q, natLitShared rnR, natLitShared Q,
      S.proof, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, h1.proof, h2.proof,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue,
      reflBoolTrue, reflBoolTrue])
  litNear { proof, x := mkRealFn ``Real.log S.x, neg := nR, cn := cnR, cd := Q, rn := rnR, rd := Q }

open Elab Term in
elab "logPi_near% " Dn:num : term => do
  return (← mkLogImageNear (← mkPiNear Dn.getNat) Dn.getNat).proof

open Elab Term in
elab "invPi_near% " Dn:num : term => do
  return (← mkInvImageNear (← mkPiNear Dn.getNat) Dn.getNat).proof

meta def mkArctanNear (u v D : ℕ) : MetaM RNear := mkSignedCertNear mkArctanPos ``Real.arctan u v D

meta def mkPiScaledNear (num den D : ℕ) : MetaM RNear := do
  let (E, P, Q, proof) ← match ← mkPiTier? D with
    | some r => pure r
    | none => do
      let (P, Q, pf) ← mkPiProof D
      pure (D, P, Q, pf)
  mulNear (← mkConstNear num den) { proof, x := mkPiE, neg := false, cn := P, cd := Q,
                                    rn := 1, rd := E }

meta def mkArctanNearGen (u v D : ℕ) : MetaM RNear := do
  if u < v then
    mkArctanNear u v D
  else if v == 0 then
    throwError "mkArctanNearGen: the argument u/v needs v > 0"
  else if u == v then
    let quarter ← mkPiScaledNear 1 4 D
    let he := mkAppN (mkConst ``arctan_diag)
      #[natLitShared u, natLitShared v, reflBoolTrue, reflBoolTrue]
    ofEqNear (mkRealFn ``Real.arctan (mkCastDivR u v)) he quarter
  else
    let inner ← mkArctanNear v u (2 * D)
    let halfPi ← mkPiScaledNear 1 2 (2 * D)
    let he := mkAppN (mkConst ``arctan_recip)
      #[natLitShared u, natLitShared v, reflBoolTrue, reflBoolTrue]
    ofEqNear (mkRealFn ``Real.arctan (mkCastDivR u v)) he (← subNear halfPi inner)

open Elab Term in
elab "arctanGen_near% " un:num vn:num Dn:num : term => do
  return (← mkArctanNearGen un.getNat vn.getNat Dn.getNat).proof

meta def cLogNear (p r q D : ℕ) : MetaM CNear := do
  let N := p * p + r * r
  let M := q * q
  let logNM ← mkLogNearOf N M (2 * D) (2 * D)
  let reRaw ← mulNear (← mkConstNear 1 2) logNM
  let heRe := mkAppN (mkConst ``clog_re_eq)
    #[natLitShared p, natLitShared r, natLitShared q, natLitShared N, natLitShared M,
      reflBoolTrue, reflBoolTrue, reflBoolTrue]
  let heIm := mkAppN (mkConst ``clog_im_eq)
    #[natLitShared p, natLitShared r, natLitShared q, reflBoolTrue, reflBoolTrue]
  let zlog := mkClogZE p r q
  return { re := ← ofEqNear (mkApp (mkConst ``Complex.re) zlog) heRe reRaw,
           im := ← ofEqNear (mkApp (mkConst ``Complex.im) zlog) heIm (← mkArctanNearGen r p D) }

open Elab Term in
elab "clog_near% " pn:num rn:num qn:num Dn:num : term => do
  let c ← cLogNear pn.getNat rn.getNat qn.getNat Dn.getNat
  let zlog := c.re.x.appArg!
  return mkAppN (mkConst ``Complex.IsNear.of_parts)
    #[zlog, toExpr c.re.neg, natLitShared c.re.cn, natLitShared c.re.cd, natLitShared c.re.rn,
      natLitShared c.re.rd, toExpr c.im.neg, natLitShared c.im.cn, natLitShared c.im.cd,
      natLitShared c.im.rn, natLitShared c.im.rd, c.re.proof, c.im.proof]

open Elab Term in
elab "expMul_near% " an:num bn:num Dn:num : term => do
  let r ← mulNear (← mkExpNear an.getNat 1 Dn.getNat) (← mkExpNear bn.getNat 1 Dn.getNat)
  return r.proof

open Elab Term in
elab "expAdd_near% " an:num bn:num Dn:num : term => do
  let r ← addNear (← mkExpNear an.getNat 1 Dn.getNat) (← mkExpNear bn.getNat 1 Dn.getNat)
  return r.proof

open Elab Term in
elab "sin_near% " un:num Dn:num : term => do
  return (← mkSinNear un.getNat 1 Dn.getNat).proof

open Elab Term in
elab "sinExp_near% " an:num bn:num Dn:num : term => do
  let r ← mulNear (← mkSinNear an.getNat 1 Dn.getNat) (← mkExpNear bn.getNat 1 Dn.getNat)
  return r.proof

open Elab Term in
elab "sinFrac_near% " un:num vn:num Dn:num : term => do
  return (← mkSinNear un.getNat vn.getNat Dn.getNat).proof

open Elab Term in
elab "sinSin_near% " un:num Dn:num : term => do
  let a ← mkSinNear un.getNat 1 Dn.getNat
  return (← mkSinImageNear a Dn.getNat).proof

open Elab Term in
elab "cosSin_near% " un:num Dn:num : term => do
  let a ← mkSinNear un.getNat 1 Dn.getNat
  return (← mkCosImageNear a Dn.getNat).proof

open Elab Term in
elab "log_near% " nn:num Dn:num : term => do
  return (← mkLogNear nn.getNat Dn.getNat).proof

open Elab Term in
elab "logred_near% " nn:num Dn:num En:num : term => do
  return (← mkLogRatReduceNear nn.getNat 1 Dn.getNat En.getNat).proof

open Elab Term in
elab "sqrt_near% " Nn:num Mn:num Dn:num : term => do
  return (← mkSqrtNear Nn.getNat Mn.getNat Dn.getNat).proof

open Elab Term in
elab "cabs_near% " ren:num imn:num Dn:num : term => do
  let z : CNear := { re := ← mkConstNear ren.getNat 1, im := ← mkConstNear imn.getNat 1 }
  return (← cAbsNear z Dn.getNat).proof

open Elab Term in
elab "deepMul_near% " bn:num Dn:num kn:num : term => do
  let mut r ← mkExpNear bn.getNat 1 Dn.getNat
  for _ in [0:kn.getNat] do
    r ← mulNear r r
  return r.proof

open Elab Term in
elab "cmulAbs_near% " arn:num ain:num brn:num bin:num Dn:num : term => do
  let za : CNear := { re := ← mkConstNear arn.getNat 1, im := ← mkConstNear ain.getNat 1 }
  let zb : CNear := { re := ← mkConstNear brn.getNat 1, im := ← mkConstNear bin.getNat 1 }
  return (← cAbsNear (← cmulNear za zb) Dn.getNat).proof

open Elab Term in
elab "finsetSumExp_near% " Dn:num Sn:term : term => do
  let inner : Term ← match Sn with
    | `(($t)) => pure t
    | t => pure t
  let shape ← match inner with
    | `(Finset.range $n:num) => pure (FinsetShape.range n.getNat)
    | `(Finset.Ico $a:num $b:num) => pure (FinsetShape.ico a.getNat b.getNat)
    | _ => throwError "finsetSumExp_near%: expected `Finset.range n` or `Finset.Ico a b` (numerals)"
  let f := Expr.lam `i (mkConst ``Nat)
    (mkApp (mkConst ``Real.exp) (mkApp3 (mkConst ``Nat.cast [.zero]) (mkConst ``Real)
      (mkConst ``Real.instNatCast) (.bvar 0))) .default
  return (← mkFinsetSumNear (fun i => mkExpNear i 1 Dn.getNat) f shape).proof

end BSN
