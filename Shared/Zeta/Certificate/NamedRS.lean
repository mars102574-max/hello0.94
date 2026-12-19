/-
Copyright (c) 2026 Salvatore Mercuri, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri, Bhavik Mehta
-/
module

public import Zeta.Certificate.Bernoulli
public import Zeta.Certificate.HardyZDefs
public import Zeta.Certificate.Cpow
public import Zeta.Certificate.HardyZ
public import Zeta.Certificate.Named

@[expose] public section

namespace BSN
open Enclosure

open Complex Complex.Stirling

open Lean Meta

meta def cutoffRS? (tn td : Nat) : Option Nat :=
  let k := Nat.sqrt (100000000000000000000 * tn / (628318530717958647694 * td))
  [k, k + 1].find? fun n ↦
    Nat.ble (628318530717958647694 * (n * n) * td) (100000000000000000000 * tn) &&
      Nat.blt (100000000000000000000 * tn) (628318530717958647692 * ((n + 1) * (n + 1)) * td)

meta def mkInvSignedNear (S : RNear) (D : ℕ) : MetaM RNear := do
  if S.neg then
    let inv ← negNear (← mkInvImageNear (← negNear S) D)
    let he := mkApp (mkConst ``inv_eq_neg_inv_neg) S.x
    ofEqNearHe (← lemmaLhs he) he inv
  else
    mkInvImageNear S D

meta def mkInvSqrtNatSealed (n D : ℕ) : MetaM RNear :=
  memoCachedNear invSqrtNatCache (n, D) do mkInvImageNear (← mkSqrtNatNear n D) D

meta def recentreExactNear (r : RNear) (B : ℕ) : MetaM RNear := do
  if r.cd == B && r.rd == B then return r
  let cnF := (r.cn * B) / r.cd
  let cnErr := r.cn * B - cnF * r.cd
  let num := r.rn * (r.cd * B) + cnErr * r.rd
  let den := r.rd * (r.cd * B)
  mkRecentreNear r cnF B ((num * B + den - 1) / den) B

meta def mainSumDenom (D : ℕ) : ℕ := 2 ^ ((2 * D).log2 + argRecentreGuard + 3)

meta def mkPiNearMain (B : ℕ) : MetaM RNear := do
  let M := B * 2 ^ 24
  sealedConst "π main sum" M do
    let some (E, P, Q, pf) ← mkPiTier? M
      | throwError "mkPiNearMain: precision {M} is beyond the 10⁵⁰ π tier"
    let π₀ : RNear := { proof := pf, x := mkPiE, neg := false, cn := P, cd := Q, rn := 1, rd := E }
    recentreExactNear π₀ M

meta structure MainSumTerm where
  nφ : Bool
  k : ℕ
  u : ℕ
  pI : Expr
  nI : Bool
  cI : ℕ
  nC : Bool
  εE : Name
  hε : Name
  hsign : Name
  hquad : Name
  gE : Expr

meta def mainSumTermNear (θ L πM : RNear) (tn td B : ℕ) : MetaM MainSumTerm := do
  let sgn (neg : Bool) (n : ℕ) : Int := if neg then -(n : Int) else n
  let (M, Pc, DI) := (πM.cd, πM.cn, B / 2)
  let num : Int := sgn θ.neg θ.cn * (td : Int) - ((tn * L.cn : ℕ) : Int)
  let N := num.natAbs
  let k := 2 * M * N / (td * B * Pc)
  let u := (2 * M * N - k * Pc * td * B) / (2 * M * td)
  let j := k % 4
  let (pI, nI, cI, Q) ← if j % 2 == 0 then mkCosPos u B DI else mkSinPos u B DI
  unless Q == B do throwError "mainSumTermNear: certificate denominator {Q} is not B = {B}"
  let flip := j == 1 || j == 2
  let (εE, hε, hsign) := if flip
    then (``quadSignNeg, ``abs_quadSignNeg, ``sfrac_not_eq_quadSignNeg_mul)
    else (``quadSignPos, ``abs_quadSignPos, ``sfrac_eq_quadSignPos_mul)
  return { nφ := decide (num < 0), k, u, pI, nI, cI, nC := if flip then !nI else nI, εE, hε, hsign,
           hquad := #[``cos_quad_nat0, ``cos_quad_nat1, ``cos_quad_nat2, ``cos_quad_nat3][j]!,
           gE := mkConst (if j % 2 == 0 then ``Real.cos else ``Real.sin) }

meta def mainSumStepNear (S θ logN invS πM : RNear) (tE htE : Expr) (tn td b B : ℕ) :
    MetaM RNear := do
  let sgn (neg : Bool) (n : ℕ) : Int := if neg then -(n : Int) else n
  let (M, Pc, rπ, DI) := (πM.cd, πM.cn, πM.rn, B / 2)
  let d ← mainSumTermNear θ logN πM tn td B
  let numX : Int := sgn S.neg S.cn * (B : Int) + (invS.cn : Int) * sgn d.nC d.cI
  let cRi := Int.fdiv numX B
  let radNum := (S.rn + invS.rn + 1) * B * td * (2 * M)
    + invS.cn * (2 * M * (td * (θ.rn + 3) + tn * logN.rn) + d.k * rπ * (td * B))
  let radDen := B * td * (2 * M)
  let rR := (radNum + radDen - 1) / radDen
  let proof := mkAppN (mkConst ``mainSumRS_step)
    #[θ.x, tE, d.gE, mkConst d.εE, natLitShared (b - 1), natLitShared b, natLitShared tn,
      natLitShared td, natLitShared d.k, natLitShared B, natLitShared DI, natLitShared M,
      toExpr θ.neg, natLitShared θ.cn, natLitShared θ.rn, natLitShared logN.cn,
      natLitShared logN.rn, natLitShared invS.cn, natLitShared invS.rn, toExpr S.neg,
      natLitShared S.cn, natLitShared S.rn, toExpr d.nφ, natLitShared d.u, natLitShared Pc,
      natLitShared rπ, toExpr d.nI, natLitShared d.cI, toExpr d.nC, toExpr (decide (cRi < 0)),
      natLitShared cRi.natAbs, natLitShared rR,
      mkConst d.hε, mkApp2 (mkConst d.hquad) (natLitShared d.k) reflBoolTrue,
      mkApp3 (mkConst d.hsign) (toExpr d.nI) (natLitShared d.cI) (natLitShared B),
      htE, reflBoolTrue, S.proof, θ.proof, logN.proof, invS.proof, πM.proof, d.pI,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue]
  return { proof, x := mkApp3 (mkConst ``mainSumRS) θ.x tE (natLitShared b),
           neg := decide (cRi < 0), cn := cRi.natAbs, cd := B, rn := rR, rd := B }

meta def mainSumPairNear (S θ L₁ A₁ L₂ A₂ πM : RNear) (tE htE : Expr) (tn td b₁ B : ℕ) :
    MetaM RNear := do
  let sgn (neg : Bool) (n : ℕ) : Int := if neg then -(n : Int) else n
  let (M, Pc, rπ, DI) := (πM.cd, πM.cn, πM.rn, B / 2)
  let d₁ ← mainSumTermNear θ L₁ πM tn td B
  let d₂ ← mainSumTermNear θ L₂ πM tn td B
  let numX : Int := sgn S.neg S.cn * (B : Int) + (A₁.cn : Int) * sgn d₁.nC d₁.cI
    + (A₂.cn : Int) * sgn d₂.nC d₂.cI
  let cRi := Int.fdiv numX B
  let radNum := (S.rn + A₁.rn + A₂.rn + 1) * B * td * (2 * M)
    + A₁.cn * (2 * M * (td * (θ.rn + 3) + tn * L₁.rn) + d₁.k * rπ * (td * B))
    + A₂.cn * (2 * M * (td * (θ.rn + 3) + tn * L₂.rn) + d₂.k * rπ * (td * B))
  let radDen := B * td * (2 * M)
  let rR := (radNum + radDen - 1) / radDen
  let lit := natLitShared
  let proof := mkAppN (mkConst ``mainSumRS_step2)
    #[lit td, lit B, lit DI, lit M, toExpr θ.neg, lit L₁.rn, lit L₂.rn, lit Pc, lit rπ,
      toExpr d₁.nI, toExpr d₂.nI, πM.proof, reflBoolTrue, reflBoolTrue, d₁.gE, d₂.gE,
      mkConst d₁.εE, mkConst d₂.εE, lit A₁.rn, lit A₂.rn, toExpr S.neg, toExpr d₁.nφ,
      toExpr d₂.nφ, toExpr d₁.nC, toExpr d₂.nC, toExpr (decide (cRi < 0)), mkConst d₁.hε,
      mkConst d₂.hε, lit (b₁ - 1), lit b₁, reflBoolTrue, lit (b₁ + 1), reflBoolTrue, lit L₁.cn,
      lit A₁.cn, lit L₂.cn, lit A₂.cn, L₁.proof, A₁.proof, L₂.proof, A₂.proof, θ.x, tE, lit tn,
      lit θ.cn, lit θ.rn, htE, θ.proof, lit d₂.k,
      mkApp2 (mkConst d₂.hquad) (lit d₂.k) reflBoolTrue, lit d₁.k,
      mkApp2 (mkConst d₁.hquad) (lit d₁.k) reflBoolTrue, lit S.rn, lit S.cn, lit d₁.u,
      reflBoolTrue, lit d₂.u, reflBoolTrue, lit d₁.cI, lit d₂.cI, lit cRi.natAbs, reflBoolTrue,
      lit rR, reflBoolTrue, mkApp3 (mkConst d₁.hsign) (toExpr d₁.nI) (lit d₁.cI) (lit B),
      mkApp3 (mkConst d₂.hsign) (toExpr d₂.nI) (lit d₂.cI) (lit B), S.proof, d₁.pI, d₂.pI]
  return { proof, x := mkApp3 (mkConst ``mainSumRS) θ.x tE (lit (b₁ + 1)),
           neg := decide (cRi < 0), cn := cRi.natAbs, cd := B, rn := rR, rd := B }

meta def mkThetaNamedRS (tE htE : Expr) (tn td D : ℕ) : MetaM RNear := do
  unless td ≤ tn do throwError "mkThetaNamedRS: needs t ≥ 1, got {tn}/{td}"
  let S := td * td + 4 * tn * tn
  let (Q, V, T4, T2) := (16 * td * td, 2 * tn, 4 * td, 2 * td)
  let Rn := 30 * tn * td * S ^ 2 + 64 * tn ^ 3 * td ^ 3 - 48 * tn * td ^ 5
  let Rd := 45 * S ^ 3
  let L ← mkLogNearOf S Q (8 * D) (8 * D)
  let A ← mkArctanNear td V D
  let halfPi ← mulNear (← mkConstNear 1 2) (← mkPiNear D)
  let logPi ← sealedConst "log π" (8 * D) (mkLogImageNear (← mkPiNear (8 * D)) (8 * D))
  let e1 ← mulNear (← mkConstNear tn T4) L
  let e2 ← mulNear (← mkConstNear 1 4) (← subNear halfPi A)
  let e4 ← mulNear (← mkConstNear tn T2) logPi
  let rPf := mkAppN (mkConst ``Real.IsNear.const) #[toExpr true, natLitShared Rn, natLitShared Rd]
  let R : RNear :=
    { proof := rPf, x := mkSfracR true Rn Rd, neg := true, cn := Rn, cd := Rd, rn := 0, rd := 1 }
  let raw ← addNear (← subNear (← subNear (← subNear e1 e2) (← mkConstNear tn T2)) e4) R
  let he := mkAppN (mkConst ``riemannSiegelThetaApproximant_two_zero_mk)
    #[tE, natLitShared tn, natLitShared td, natLitShared S, natLitShared Q, natLitShared V,
      natLitShared T4, natLitShared T2, natLitShared Rn, natLitShared Rd, htE,
      reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue,
      reflBoolTrue, reflBoolTrue, reflBoolTrue]
  let lhs := mkAppN (mkConst ``riemannSiegelThetaApproximant) #[natLitShared 2, natLitShared 0, tE]
  ofEqNearHe lhs he raw

meta def mkTwoPiSealed (D : ℕ) : MetaM (RNear × RNear) := do
  let piN ← sealedConst "π" D (mkPiNear D)
  let twoPi ← sealedConst "2π" D (mulNear (← mkConstNear 2 1) piN)
  let invTwoPi ← sealedConst "(2π)⁻¹" D (mkInvImageNear twoPi D)
  return (twoPi, invTwoPi)

meta def mkTNamedRS (tE htE : Expr) (tn td D : ℕ) : MetaM RNear := do
  let (_, invTwoPi) ← mkTwoPiSealed D
  let T ← mulNear (← mkConstNear tn td) invTwoPi
  let heT := mkAppN (mkConst ``t_div_two_pi_mk) #[tE, natLitShared tn, natLitShared td, htE]
  withPhase "RS: rename t/(2π)" (ofEqNearHe (← lemmaLhs heT) heT T)

meta def mainSumSealEvery : ℕ := 128

meta def c1ExtraBits (tn td ν : ℕ) : ℕ :=
  let pi := 3.141592653589793
  let p  := Float.sqrt (tn.toFloat / (td.toFloat * 2 * pi)) - ν.toFloat
  let c  := (Float.cos (2 * pi * p)).abs
  if c ≥ 1.0 then 0 else 4 * (Float.log2 (1.0 / c)).ceil.toUInt64.toNat

meta def mkHardyZNamedRS (tE htE : Expr) (tn td D : ℕ) (withC₁ : Bool := true) :
    MetaM RNear := do
  let θ ← withPhase "RS: theta" (mkThetaNamedRS tE htE tn td D)
  let θE := θ.x
  let some ν := cutoffRS? tn td
  | throwError "mkHardyZNamedRS: endpoint {tn}/{td} lies within the d20 π-margin of a 2πk² \
    boundary; move the endpoint"
  let hν := mkAppN (mkConst ``floor_sqrt_eq_dec)
      #[tE, natLitShared tn, natLitShared td, natLitShared ν, htE, reflBoolTrue, reflBoolTrue,
        reflBoolTrue]
  let (twoPi, _) ← mkTwoPiSealed D
  let T ← mkTNamedRS tE htE tn td D
  let heT := mkAppN (mkConst ``t_div_two_pi_mk) #[tE, natLitShared tn, natLitShared td, htE]
  let sqrtT ← mkSqrtImageNear T D
  let S ← withPhase "RS: main sum" do
      let B := mainSumDenom D
      let θB ← recentreExactNear θ B
      let πM ← mkPiNearMain B
      let mut S : RNear ← recentreExactNear (← ofEqNearHe
        (mkApp3 (mkConst ``mainSumRS) θE tE (natLitShared 1))
        (mkApp2 (mkConst ``main_sum_rs_one) θE tE)
        (← mkCosImageNear θ D)) B
      let terms (n : ℕ) : MetaM (RNear × RNear) := do
        let logN ← withPhase "RS: log term" (sealedConst s!"log {n} main sum" B
          (do recentreExactNear (← cachedNear (mkLogNearOf n 1 D D)) B))
        let invSqrtN ← withPhase "RS: inv sqrt" (sealedConst s!"1/√{n} main sum" B
          (do recentreExactNear (← mkInvSqrtNatSealed n D) B))
        return (logN, invSqrtN)
      let mut n := 2
      let mut steps := 0
      while n ≤ ν do
        if n + 1 ≤ ν then
          let (L₁, A₁) ← terms n
          let (L₂, A₂) ← terms (n + 1)
          S ← withPhase "RS: step pair" (mainSumPairNear S θB L₁ A₁ L₂ A₂ πM tE htE tn td n B)
          n := n + 2
        else
          let (L, A) ← terms n
          S ← withPhase "RS: step" (mainSumStepNear S θB L A πM tE htE tn td n B)
          n := n + 1
        steps := steps + 1
        if steps % mainSumSealEvery == 0 && n ≤ ν then
          S ← withPhase "RS: seal main sum" (cachedNear (pure S))
      S ← withPhase "RS: two mul" (addNear S S)
      let hSe := mkApp3 (mkConst ``main_sum_of_phase_eq) θE tE (natLitShared ν)
      ofEqNearHe (← lemmaLhs hSe) hSe S
  let Cmul : RNear ← withPhase "RS: fourth root term" do
    let root ← withPhase "RS: 4th root inv"
      (mkInvImageNear (← mkSqrtImageNear sqrtT D) D)
    let heQ := mkApp2 (mkConst ``rpow_neg_quarter_mk) T.x
      (mkAppN (mkConst ``t_div_two_pi_nonneg) #[tE, natLitShared tn, natLitShared td, htE])
    let root ← withPhase "RS: rename 1/⁴√(t/(2π))" (ofEqNearHe (← lemmaLhs heQ) heQ root)
    let sgn ← withPhase "RS : sign" do
      if ν % 2 == 0 then
        let he := mkApp2 (mkConst ``neg_one_pow_even_mk) (natLitShared ν) reflBoolTrue
        ofEqNearHe (← lemmaLhs he) he (← mkRatConstNear 1)
      else
        let he := mkApp2 (mkConst ``neg_one_pow_odd_mk) (natLitShared ν) reflBoolTrue
        ofEqNearHe (← lemmaLhs he) he (← mkRatConstNear (-1))
    (mulNear sgn root)
  let C₀ : RNear ← withPhase "RS : zero order term" do
    let p ← subNear sqrtT (← mkConstNear ν 1)
    let num_in ← mulNear twoPi
      (← subNear (← subNear (← mulNear p p) p) (← mkConstNear 1 16))
    let n ← mkCosImageNear num_in D
    let den_in ← mulNear twoPi p
    let d ← mkCosImageNear den_in D
    let raw ← mulNear (← mkInvSignedNear d D) n
    let he := mkApp2 (mkConst ``correction_mk) p.x
      (mkAppN (mkConst ``cos_two_pi_p_ne_zero_mk)
      #[tE, natLitShared tn, natLitShared td, natLitShared ν, htE, reflBoolTrue, reflBoolTrue, hν])
    ofEqNearHe (← lemmaLhs he) he raw
  unless withC₁ do
    return ← withPhase "RS: assemble" do
      let heZ := mkAppN (mkConst ``hardyZApproximantRS₀_eq) #[tE, natLitShared ν, hν]
      ofEqNearHe (← lemmaLhs heZ) heZ (← subNear S (← mulNear Cmul C₀))
  let C₁ : RNear ← withPhase "RS: first order term" do
    let bits := c1ExtraBits tn td ν
    if bits > 200 then
      throwError "mkHardyZNamedRS: first-order denominator term cos(2πp) at {tn}/{td} needs \
        {bits} extra bits; endpoint is too close to 1/4 or 3/4"
    let D₁ := D * 2 ^ bits
    let piN₁ ← sealedConst "π" D₁ (mkPiNear D₁)
    let (twoPi₁, invTwoPi₁) ← mkTwoPiSealed D₁
    let T₁ ← mulNear (← mkConstNear tn td) invTwoPi₁
    let T₁ ← ofEqNearHe (← lemmaLhs heT) heT T₁
    let p ← subNear (← mkSqrtImageNear T₁ D₁) (← mkConstNear ν 1)
    let φ ← mulNear twoPi₁ (← subNear (← subNear (← mulNear p p) p) (← mkConstNear 1 16))
    let φ' ← mulNear twoPi₁ (← subNear (← mulNear (← mkConstNear 2 1) p) (← mkConstNear 1 1))
    let φ'' ← sealedConst "4π" D₁ (mulNear (← mkConstNear 4 1) piN₁)
    let φ₂' ← mulNear φ' φ'
    let φ₃' ← mulNear φ₂' φ'
    let cosφ ← mkCosImageNear φ D₁
    let sinφ ← mkSinImageNear φ D₁
    let R₀ := cosφ
    let R₁ ← negNear (← mulNear φ' sinφ)
    let R₂ ← subNear (← negNear (← mulNear φ₂' cosφ)) (← mulNear φ'' sinφ)
    let R₃ ← subNear (← mulNear φ₃' sinφ)
      (← mulNear (← mulNear (← mulNear (← mkConstNear 3 1) φ') φ'') cosφ)
    let twoPiP ← mulNear twoPi₁ p
    let C ← mkCosImageNear twoPiP D₁
    let heC :=
        mkAppN (mkConst ``cos_two_pi_p_ne_zero_mk) #[tE, natLitShared tn, natLitShared td,
                                                            natLitShared ν, htE, reflBoolTrue,
                                                            reflBoolTrue, hν]
    let S ← mkSinImageNear twoPiP D₁
    let piSq₁ ← sealedConst "π²" D₁ (mulNear piN₁ piN₁)
    let fourPiSq₁ ← sealedConst "4π²" D₁ (mulNear (← mkConstNear 4 1) piSq₁)
    let eightPiCube₁ ← sealedConst "8π³" D₁
      (mulNear (← mkConstNear 8 1) (← mulNear piSq₁ piN₁))
    let C' ← negNear (← mulNear twoPi₁ S)
    let C'' ← negNear (← mulNear fourPiSq₁ C)
    let C''' ← mulNear eightPiCube₁ S
    let invC ← mkInvSignedNear C D₁
    let Ψ ← mulNear invC R₀
    let heΨ := mkAppN (mkConst ``correction_mk) #[p.x, heC]
    let Ψ ← ofEqNearHe (← lemmaLhs heΨ) heΨ Ψ
    let Ψ' ← mulNear invC (← subNear R₁ (← mulNear C' Ψ))
    let heΨ' := mkAppN (mkConst ``deriv_correction_mk) #[p.x, heC]
    let Ψ' ← ofEqNearHe (← lemmaLhs heΨ') heΨ' Ψ'
    let Ψ'' ← mulNear invC
      (← subNear (← subNear R₂ (← mulNear (← mulNear (← mkConstNear 2 1) C') Ψ'))
        (← mulNear C'' Ψ))
    let heΨ'' := mkAppN (mkConst ``iteratedDeriv_two_correction_mk) #[p.x, heC]
    let Ψ'' ← ofEqNearHe (← lemmaLhs heΨ'') heΨ'' Ψ''
    let Ψ''' ← mulNear invC
      (← subNear
        (← subNear (← subNear R₃ (← mulNear (← mulNear (← mkConstNear 3 1) C') Ψ''))
          (← mulNear (← mulNear (← mkConstNear 3 1) C'') Ψ'))
        (← mulNear C''' Ψ))
    let heΨ''' := mkAppN (mkConst ``iteratedDeriv_three_correction_mk) #[p.x, heC]
    let Ψ''' ← ofEqNearHe (← lemmaLhs heΨ''') heΨ''' Ψ'''
    let inv96PiSq₁ ← sealedConst "(96π²)⁻¹" D₁
      (mkInvImageNear (← mulNear (← mkConstNear 96 1) piSq₁) D₁)
    let C₁ ← negNear (← mulNear Ψ''' inv96PiSq₁)
    let heC₁ := mkApp (mkConst ``correctionLinear_mk) p.x
    ofEqNearHe (← lemmaLhs heC₁) heC₁ C₁
  withPhase "RS: assemble" do
    let heZ := mkAppN (mkConst ``hardyZApproximantRS_eq) #[tE, natLitShared ν, hν]
    ofEqNearHe (← lemmaLhs heZ) heZ
      (← subNear S (← mulNear Cmul (← addNear C₀ (← mulNear C₁ (← mkInvImageNear sqrtT D)))))

open Elab Term in
elab "hardyZNamedRS% "  tnn:num tdn:num Dn:num : term => do
  let tn := tnn.getNat; let td := tdn.getNat
  let tE := sfracExpr false tn td
  let htE := mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) tE
  return (← mkHardyZNamedRS tE htE tn td Dn.getNat).proof

example := hardyZNamedRS% 1500 10 100000000

meta def mkErrStrongNamedRS (tE htE : Expr) (tn td D : ℕ) (withC₁ : Bool := true) :
    MetaM RNear := do
  let T ← mkTNamedRS tE htE tn td D
  let q ← withPhase "RS error : 4th root" (mkSqrtImageNear (← mkSqrtImageNear T D) D)
  let qT ← withPhase "RS error: 5/4th power" (mulNear q T)
  let T₅ ← withPhase "RS error: 5th power root inv" (mkInvImageNear qT D)
  let T₁₅ ← withPhase "RS error: 15th power root inv"
    (mkInvImageNear (← mulNear (← mulNear qT qT) qT) D)
  let err ← withPhase "RS error: main error"
    (addNear (← mulNear (← mkConstNear 25 4) T₅) (← mulNear (← mkConstNear 1 32) T₁₅))
  let err ← if withC₁ then pure err else
    withPhase "RS error: linear term" do
      addNear err (← mulNear (← mkConstNear 13 10)
        (← mkInvImageNear (← mulNear (← mulNear q q) q) D))
  let herr :=
      mkAppN (mkConst (if withC₁ then ``hardyZErrorBoundRS_mk else ``hardyZErrorBoundRS₀_mk))
    #[tE, natLitShared tn, natLitShared td, htE, reflBoolTrue, reflBoolTrue]
  ofEqNearHe (← lemmaLhs herr) herr err

meta def mkHardyZCachedRS (tE htE : Expr) (tn td D : ℕ) (withC₁ : Bool := true) :
    MetaM RNear :=
  memoCachedNearAt (if withC₁ then hardyZNamedCacheRS else hardyZNamedCacheRS₀) (tn, td, D) tE do
    let r ← mkHardyZNamedRS tE htE tn td D withC₁
    let xC := mkAppN (mkConst (if withC₁ then ``hardyZApproximantRS else ``hardyZApproximantRS₀))
      #[tE]
    ofEqNearAt xC (mkReflR r.x) r

structure HardyZSiteRS where
  x : Expr
  tn : ℕ
  td : ℕ
  htE : Expr
  tE : Expr
  he : Expr

meta def siteDRS (s : HardyZSiteRS) (D? : Option ℕ) : ℕ :=
  D?.getD (100000000 * max 1 (s.tn / (30 * s.td)))

open Elab Tactic Term in
meta def resolveHardyZSiteRS (x : Expr) (who : String) : MetaM HardyZSiteRS := do
  let x' ← headTo x ``hardyZApproximantRS
  let args := x'.getAppArgs
  unless x'.getAppFn.constName? == some ``hardyZApproximantRS && args.size == 1 do
    throwError "{who}: expected `hardyZApproximantRS t`, got {x}"
  let (tneg, tn, td, htE, tE) ← recognizeRat' args[0]!
  if tneg || tn == 0 then throwError "{who}: t must be positive"
  return { x, tn, td, htE, tE, he := mkReflR (mkAppN (mkConst ``hardyZApproximantRS) #[tE]) }

meta def mkHardyZSiteNearRS (s : HardyZSiteRS) (D? : Option ℕ := none) (withC₁ : Bool := true) :
    MetaM RNear := do
  let r ← withPhase s!"Zeta.hardyZ enclosure t={s.tn}/{s.td}"
    (mkHardyZCachedRS s.tE s.htE s.tn s.td (siteDRS s D?) withC₁)
  ofEqNearAt s.x s.he r

meta def hardySignChangeSitesRS (sa sb : HardyZSiteRS) (D? : Option ℕ := none)
    (withC₁ : Bool := true) : MetaM Expr := do
  let mkSide (s : HardyZSiteRS) : MetaM (RNear × Expr) := do
    let named ← mkHardyZSiteNearRS s D? withC₁
    unless named.rn * named.cd < named.cn * named.rd do
      throwError "hardy_sign_change_rs: the enclosure of Z̃ at {s.tE} does not separate from \
        zero at working precision {siteDRS s D?}"
    return (named, s.x)
  let (ra, aE) ← mkSide sa
  let (rb, bE) ← mkSide sb
  mulNegOfSignsNear "hardy_sign_change_rs" ra aE rb bE

meta def hardySignChangeCoreRS (a b : Expr) (D? : Option ℕ := none) : MetaM Expr := do
  hardySignChangeSitesRS (← resolveHardyZSiteRS a "hardy_sign_change")
    (← resolveHardyZSiteRS b "hardy_sign_change") D?

open Elab Tactic Term in
elab "hardy_sign_change_rs" : tactic => do
  let ty ← (← getMainGoal).getType
  let_expr LT.lt _ _ lhs _ := ty
    | throwError "hardy_sign_change_rs: goal must be `Z̃(l) * Z̃(r) < 0`"
  let_expr HMul.hMul _ _ _ _ a b := lhs
    | throwError "hardy_sign_change_rs: expected a product on the left"
  let pf ← hardySignChangeCoreRS a b
  liftMetaFinishingTactic (·.assign pf)

meta def mkErrBoundLoRS (sn sd D : ℕ) (withC₁ : Bool) : MetaM (Expr × RNear) := do
  let sE := mkSfracR false sn sd
  let r ← memoCachedNear errBoundLoCacheRS (sn, sd, D, withC₁) do
    let hsE := mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) sE
    mkErrStrongNamedRS sE hsE sn sd D withC₁
  return (sE, r)

meta def hardyErrOkSiteRS (s : HardyZSiteRS) (bnd : Expr) (D? : Option ℕ := none)
    (withC₁ : Bool := true) (lo? : Option (ℕ × ℕ) := none) : MetaM Expr := do
  let D := siteDRS s D?
  let hx ← mkHardyZSiteNearRS s (some D) withC₁
  if let some (sn, sd) := lo? then
    if 1 ≤ sn && 1 ≤ sd && 1 ≤ s.td && sn * s.td ≤ s.tn * sd then
      let (sE, rLo) ← withPhase "errStrong enclosure (batch)" (mkErrBoundLoRS sn sd D withC₁)
      let bndLo := mkApp (mkConst (if withC₁ then ``hardyZErrorBoundRS else ``hardyZErrorBoundRS₀))
        sE
      let heLo ← ofEqNearAt bndLo (mkReflR rLo.x) rLo
      if normGtMarginOk hx heLo then
        let hsE := mkApp2 (Expr.const ``Eq.refl [1]) (mkConst ``Real) sE
        return mkAppN (mkConst (if withC₁ then ``norm_gt_hardyZErrorBoundRS_of_le
            else ``norm_gt_hardyZErrorBoundRS₀_of_le))
          #[s.x, sE, s.tE, natLitShared sn, natLitShared sd, natLitShared s.tn, natLitShared s.td,
            hsE, s.htE, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue,
            mkNormGtOfIsNear s.x bndLo hx heLo]
  let rE ← withPhase s!"errStrong enclosure t={s.tn}/{s.td}"
    (cachedNear (mkErrStrongNamedRS s.tE s.htE s.tn s.td D withC₁))
  let he ← ofEqNearAt bnd (mkReflR rE.x) rE
  unless normGtMarginOk hx he do
    throwError "hardy_error_ok_rs: at {s.tE}, the error bound is not below |Z̃| at working \
      precision {D}"
  return mkNormGtOfIsNear s.x bnd hx he

meta def hardyErrOkCoreRS (x bnd : Expr) (D? : Option ℕ := none) : MetaM Expr := do
  hardyErrOkSiteRS (← resolveHardyZSiteRS x "hardy_error_ok") bnd D?

open Elab Tactic Term in
elab "hardy_error_ok_rs" : tactic => do
  let ty ← (← getMainGoal).getType
  let_expr GT.gt _ _ lhs rhs := ty
    | throwError "hardy_error_ok_rs: goal must be `‖Z̃(t)‖ > hardyZErrorBoundRS t`"
  let_expr Norm.norm _ _ x := lhs
    | throwError "hardy_error_ok_rs: expected a norm on the left"
  let pf ← hardyErrOkCoreRS x rhs
  liftMetaFinishingTactic (·.assign pf)

end BSN
