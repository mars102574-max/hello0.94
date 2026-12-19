/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Enclosure.Defs
public import Enclosure.BinarySplit.Defs
public import Native.Eval.Log
public import Native.Eval.Arctan
public import Native.Eval.Fix

@[expose] public section

namespace Native

open Enclosure BSN

def cutoffOk (tn td ν : Nat) : Bool :=
  Nat.ble 1 td &&
  Nat.ble (Nat.mul (Nat.mul 628318530717958647694 (Nat.mul ν ν)) td)
    (Nat.mul 100000000000000000000 tn) &&
  Nat.blt (Nat.mul 100000000000000000000 tn)
    (Nat.mul (Nat.mul 628318530717958647692 (Nat.mul (ν + 1) (ν + 1))) td)

def cutoff (tn td : Nat) : Option Nat :=
  let ν := Nat.sqrt (100000000000000000000 * tn / (628318530717958647693 * td))
  if cutoffOk tn td ν then some ν else none

def twoPi : Option Encl := (Encl.const false 2 1).mul piEncl

def tDivTwoPi (tn td Q : Nat) : Option Encl :=
  twoPi.bind fun P => (P.inv Q).bind fun P' => Encl.mulR (Encl.const false tn td) P' Q

structure ThetaConsts where
  S : Nat
  Q : Nat
  V : Nat
  T4 : Nat
  T2 : Nat
  Rn : Nat
  Rd : Nat

def thetaConsts (tn td : Nat) : ThetaConsts :=
  let S := td * td + 4 * tn * tn
  ⟨S, 16 * td * td, 2 * tn, 4 * td, 2 * td,
    30 * tn * td * S ^ 2 + 64 * tn ^ 3 * td ^ 3 - 48 * tn * td ^ 5, 45 * S ^ 3⟩

def thetaOk (tn td : Nat) (c : ThetaConsts) : Bool :=
  Nat.ble 1 tn && Nat.ble 1 td &&
  Nat.beq c.S ((td.mul td).add ((Nat.mul 4 tn).mul tn)) &&
  Nat.beq c.Q ((Nat.mul 16 td).mul td) && Nat.beq c.V (Nat.mul 2 tn) &&
  Nat.beq c.T4 (Nat.mul 4 td) && Nat.beq c.T2 (Nat.mul 2 td) &&
  Nat.beq (c.Rn.add ((Nat.mul 48 tn).mul (td.pow 5)))
    (((Nat.mul 30 tn).mul td).mul (c.S.pow 2) |>.add ((Nat.mul 64 (tn.pow 3)).mul (td.pow 3))) &&
  Nat.beq c.Rd (Nat.mul 45 (c.S.pow 3))

def thetaWith (tn td W Q : Nat) (c : ThetaConsts) (logPi : Option Encl) : Option Encl :=
  if thetaOk tn td c then
    (logRatSigned c.S c.Q W).bind fun lSQ =>
    (Encl.mulR (Encl.const false tn c.T4) lSQ Q).bind fun a₁ =>
    (arctanRat td c.V W).bind fun atn =>
    (Encl.mulR (Encl.const false 1 2) piEncl Q).bind fun hp =>
    (Encl.subR hp atn Q).bind fun d =>
    (Encl.mulR (Encl.const false 1 4) d Q).bind fun a₂ =>
    logPi.bind fun lp =>
    (Encl.mulR (Encl.const false tn c.T2) lp Q).bind fun a₃ =>
    (Encl.subR a₁ a₂ Q).bind fun s₁ =>
    (Encl.subR s₁ (Encl.const false tn c.T2) Q).bind fun s₂ =>
    (Encl.subR s₂ a₃ Q).bind fun s₃ =>
    Encl.addR s₃ (Encl.const true c.Rn c.Rd) Q
  else none

def theta (tn td W : Nat) (logPi : Option Encl) : Option Encl :=
  thetaWith tn td W (dyadic W) (thetaConsts tn td) logPi

def thetaFOk (tn td : Nat) (c : ThetaConsts) : Bool :=
  thetaOk tn td c && Nat.ble 1 c.T4 && Nat.ble 1 c.T2 && Nat.ble 1 c.Rd

def thetaF (tn td W Q : Nat) (c : ThetaConsts) (H lp : Fx) : Option Fx :=
  if thetaFOk tn td c then
    (logRatSigned c.S c.Q W).bind fun lSQ => (Fx.ofEncl Q lSQ).bind fun L =>
    (arctanRat td c.V W).bind fun atn => (Fx.ofEncl Q atn).map fun A =>
    Fx.add (Fx.sub (Fx.sub (Fx.sub (Fx.mul Q (Fx.ofRat false tn c.T4 Q) L)
        (Fx.divNat 4 (Fx.sub H A))) (Fx.ofRat false tn c.T2 Q))
        (Fx.mul Q (Fx.ofRat false tn c.T2 Q) lp))
      (Fx.ofRat true c.Rn c.Rd Q)
  else none

def invSqrtNat (n Q : Nat) : Option Encl := ((Encl.const false n 1).sqrt Q).bind (·.inv Q)

structure TermTable where
  Q : Nat
  H : Option Fx
  trig : Array (Option (Fx × Fx))
  tp : Option Fx
  itp : Option Fx
  logPi : Option Encl
  logPiF : Option Fx
  lg : Array (Option Fx)
  isq : Array (Option Fx)

def termTable (N W : Nat) : TermTable :=
  { Q := dyadic W
    H := (Fx.ofEncl (dyadic W) piEncl).map (Fx.divNat 2)
    trig := match (Fx.ofEncl (dyadic W) piEncl).map (Fx.divNat 2) with
      | some H => Fx.trigTable (dyadic W) H
      | none => #[]
    tp := twoPi.bind (Fx.ofEncl (dyadic W))
    itp := (twoPi.bind (·.inv (dyadic W))).bind (Fx.ofEncl (dyadic W))
    logPi := log piEncl W
    logPiF := (log piEncl W).bind (Fx.ofEncl (dyadic W))
    lg := Array.ofFn (n := N + 1) fun i => (logNat i W).bind (Fx.ofEncl (dyadic W))
    isq := Array.ofFn (n := N + 1) fun i => (invSqrtNat i (dyadic W)).bind (Fx.ofEncl (dyadic W)) }

def cosSinE (tab : TermTable) (X : Encl) : Option (Encl × Encl) :=
  tab.H.bind fun H => (Fx.ofEncl tab.Q X).bind fun XF =>
    (Fx.cosSinT tab.Q H tab.trig XF).map fun cs => (Fx.toEncl tab.Q cs.1, Fx.toEncl tab.Q cs.2)

def lgAt (tab : TermTable) (n W : Nat) : Option Fx :=
  match tab.lg[n]? with
  | some o => o
  | none => (logNat n W).bind (Fx.ofEncl tab.Q)

def isqAt (tab : TermTable) (n : Nat) : Option Fx :=
  match tab.isq[n]? with
  | some o => o
  | none => (invSqrtNat n tab.Q).bind (Fx.ofEncl tab.Q)

def smallFactor (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel + 1, d => if n < d * d then n else if n % d == 0 then d else smallFactor n fuel (d + 1)

def angleEntry (tab : TermTable) (H T : Fx) (W : Nat) (arr : Array (Option (Fx × Fx))) :
    Option (Fx × Fx) :=
  if arr.size ≤ 1 then some (Fx.ofInt tab.Q 1, Fx.zero)
  else if smallFactor arr.size arr.size 2 < arr.size &&
      smallFactor arr.size arr.size 2 * (arr.size / smallFactor arr.size arr.size 2) == arr.size
  then
    (arr[smallFactor arr.size arr.size 2]?.join).bind fun a =>
      (arr[arr.size / smallFactor arr.size arr.size 2]?.join).map fun b => Fx.rotate tab.Q a b
  else (lgAt tab arr.size W).bind fun L => Fx.cosSinT tab.Q H tab.trig (Fx.mul tab.Q T L)

def anglesAux (tab : TermTable) (H T : Fx) (W : Nat) :
    Nat → Array (Option (Fx × Fx)) → Array (Option (Fx × Fx))
  | 0, arr => arr
  | k + 1, arr => anglesAux tab H T W k (arr.push (angleEntry tab H T W arr))

def sumTerms (tab : TermTable) (A : Array (Option (Fx × Fx))) : Nat → Option (Fx × Fx)
  | 0 => some (Fx.zero, Fx.zero)
  | k + 1 => (sumTerms tab A k).bind fun S =>
      (A[k + 1]?.join).bind fun cs => (isqAt tab (k + 1)).map fun isq =>
        (Fx.add S.1 (Fx.mul tab.Q cs.1 isq), Fx.add S.2 (Fx.mul tab.Q cs.2 isq))

def mainSumF (θ : Fx) (tn td : Nat) (tab : TermTable) (W ν : Nat) : Option Fx :=
  if Nat.ble 1 td then
    tab.H.bind fun H => (Fx.cosSinT tab.Q H tab.trig θ).bind fun cs =>
      (sumTerms tab (anglesAux tab H (Fx.ofRat false tn td tab.Q) W (ν + 1) #[]) ν).map fun S =>
        Fx.add (Fx.mul tab.Q cs.1 (Fx.tighten tab.Q S.1)) (Fx.mul tab.Q cs.2 (Fx.tighten tab.Q S.2))
  else none

def mainSum (θE : Encl) (tn td : Nat) (tab : TermTable) (W ν : Nat) : Option Encl :=
  (Fx.ofEncl tab.Q θE).bind fun θ => (mainSumF θ tn td tab W ν).map (Fx.toEncl tab.Q)

structure CorrLeaves where
  tp : Encl
  C : Encl
  S : Encl
  iC : Encl
  cφ : Encl
  sφ : Encl

def corrLeaves (tab : TermTable) (P : Encl) (Q : Nat) : Option CorrLeaves :=
  twoPi.bind fun tp =>
  (Encl.mulR tp P Q).bind fun a =>
  (cosSinE tab a).bind fun CS =>
  (CS.1.inv Q).bind fun iC =>
  (Encl.mulR P P Q).bind fun pp =>
  (Encl.subR pp P Q).bind fun q₁ =>
  (Encl.subR q₁ (Encl.const false 1 16) Q).bind fun q₂ =>
  (Encl.mulR tp q₂ Q).bind fun b =>
  (cosSinE tab b).bind fun cs =>
  some ⟨tp, CS.1, CS.2, iC, cs.1, cs.2⟩

def correction (L : CorrLeaves) (Q : Nat) : Option Encl := Encl.mulR L.iC L.cφ Q

def corrA (L : CorrLeaves) (P : Encl) (Q : Nat) : Option Encl :=
  (Encl.mulR (Encl.const false 2 1) P Q).bind fun p₂ =>
  (Encl.subR p₂ (Encl.const false 1 1) Q).bind fun d => Encl.mulR L.tp d Q

structure CorrAux where
  A : Encl
  Y : Encl
  pi2 : Encl
  pi3 : Encl
  Z₂ : Encl

def corrAux (L : CorrLeaves) (P : Encl) (Q : Nat) : Option CorrAux :=
  (corrA L P Q).bind fun A =>
  (Encl.mulR L.tp L.S Q).bind fun Y =>
  (Encl.mulR piEncl piEncl Q).bind fun pi2 =>
  (Encl.mulR pi2 piEncl Q).bind fun pi3 =>
  (Encl.mulR (Encl.const false 4 1) pi2 Q).bind fun f =>
  (Encl.mulR f L.C Q).bind fun Z₂ =>
  some ⟨A, Y, pi2, pi3, Z₂⟩

def deriv1 (L : CorrLeaves) (X : CorrAux) (ψ : Encl) (Q : Nat) : Option Encl :=
  (Encl.mulR X.A L.sφ Q).bind fun a =>
  (Encl.mulR X.Y.negate ψ Q).bind fun b =>
  (Encl.subR a.negate b Q).bind fun c => Encl.mulR L.iC c Q

def deriv2 (L : CorrLeaves) (X : CorrAux) (ψ ψ₁ : Encl) (Q : Nat) : Option Encl :=
  (Encl.mulR X.A X.A Q).bind fun aa =>
  (Encl.mulR aa L.cφ Q).bind fun t₁ =>
  (Encl.mulR (Encl.const false 4 1) piEncl Q).bind fun fp =>
  (Encl.mulR fp L.sφ Q).bind fun t₂ =>
  (Encl.mulR (Encl.const false 2 1) X.Y.negate Q).bind fun ty =>
  (Encl.mulR ty ψ₁ Q).bind fun t₃ =>
  (Encl.mulR X.Z₂.negate ψ Q).bind fun t₄ =>
  (Encl.subR t₁.negate t₂ Q).bind fun s₁ =>
  (Encl.subR s₁ t₃ Q).bind fun s₂ =>
  (Encl.subR s₂ t₄ Q).bind fun s₃ => Encl.mulR L.iC s₃ Q

def deriv3 (L : CorrLeaves) (X : CorrAux) (ψ ψ₁ ψ₂ : Encl) (Q : Nat) : Option Encl :=
  (Encl.mulR X.A X.A Q).bind fun aa =>
  (Encl.mulR aa X.A Q).bind fun aaa =>
  (Encl.mulR aaa L.sφ Q).bind fun t₁ =>
  (Encl.mulR (Encl.const false 3 1) X.A Q).bind fun ta =>
  (Encl.mulR (Encl.const false 4 1) piEncl Q).bind fun fp =>
  (Encl.mulR ta fp Q).bind fun tafp =>
  (Encl.mulR tafp L.cφ Q).bind fun t₂ =>
  (Encl.mulR (Encl.const false 3 1) X.Y.negate Q).bind fun ty =>
  (Encl.mulR ty ψ₂ Q).bind fun t₃ =>
  (Encl.mulR (Encl.const false 3 1) X.Z₂.negate Q).bind fun tz =>
  (Encl.mulR tz ψ₁ Q).bind fun t₄ =>
  (Encl.mulR (Encl.const false 8 1) X.pi3 Q).bind fun ep =>
  (Encl.mulR ep L.S Q).bind fun eps =>
  (Encl.mulR eps ψ Q).bind fun t₅ =>
  (Encl.subR t₁ t₂ Q).bind fun s₁ =>
  (Encl.subR s₁ t₃ Q).bind fun s₂ =>
  (Encl.subR s₂ t₄ Q).bind fun s₃ =>
  (Encl.subR s₃ t₅ Q).bind fun s₄ => Encl.mulR L.iC s₄ Q

def correctionLinear (X : CorrAux) (ψ₃ : Encl) (Q : Nat) : Option Encl :=
  (Encl.mulR (Encl.const false 96 1) X.pi2 Q).bind fun n =>
  (n.inv Q).bind fun i => (Encl.mulR ψ₃ i Q).map Encl.negate

def corrLinear (L : CorrLeaves) (P ψ : Encl) (Q : Nat) : Option Encl :=
  (corrAux L P Q).bind fun X =>
  (deriv1 L X ψ Q).bind fun ψ₁ =>
  (deriv2 L X ψ ψ₁ Q).bind fun ψ₂ =>
  (deriv3 L X ψ ψ₁ ψ₂ Q).bind fun ψ₃ =>
  correctionLinear X ψ₃ Q

structure ApproxParts where
  S₂ : Encl
  sqT : Encl
  sgnq : Encl
  P : Encl
  L : CorrLeaves

def approxParts (tab : TermTable) (tn td W Q ν : Nat) : Option ApproxParts :=
  (theta tn td W tab.logPi).bind fun θE =>
  (mainSum θE tn td tab W ν).bind fun S =>
  (Encl.mulR (Encl.const false 2 1) S Q).bind fun S₂ =>
  (tDivTwoPi tn td Q).bind fun T =>
  (T.sqrt Q).bind fun sqT =>
  (sqT.sqrt Q).bind fun q =>
  (q.inv Q).bind fun iq =>
  (Encl.mulR (Encl.const (ν % 2 == 1) 1 1) iq Q).bind fun sgnq =>
  (Encl.subR sqT (Encl.const false ν 1) Q).bind fun P =>
  (corrLeaves tab P Q).bind fun L =>
  some ⟨S₂, sqT, sgnq, P, L⟩

def approx₁Of (A : ApproxParts) (Q : Nat) : Option Encl :=
  (correction A.L Q).bind fun ψ =>
  (corrLinear A.L A.P ψ Q).bind fun c₁ =>
  (A.sqT.inv Q).bind fun isq =>
  (Encl.mulR c₁ isq Q).bind fun c =>
  (Encl.addR ψ c Q).bind fun k =>
  (Encl.mulR A.sgnq k Q).bind fun b => Encl.subR A.S₂ b Q

def endpointPos (tn td : Nat) : Bool := Nat.ble 1 tn && Nat.ble 1 td

def approxPartsAt (tab : TermTable) (tn td W : Nat) : Option (Nat × ApproxParts) :=
  if endpointPos tn td then
    (cutoff tn td).bind fun ν => (approxParts tab tn td W (dyadic W) ν).map fun A => (ν, A)
  else none

def approx₁ (tab : TermTable) (tn td W : Nat) : Option Encl :=
  (approxPartsAt tab tn td W).bind fun (_, A) => approx₁Of A (dyadic W)

def errBoundWith (tn td Q : Nat) : Option Encl :=
  if Nat.ble 1 tn && Nat.ble 1 td then
    (tDivTwoPi tn td Q).bind fun T =>
    (T.sqrt Q).bind fun s =>
    (s.sqrt Q).bind fun q =>
    (Encl.mulR q T Q).bind fun qT =>
    (qT.inv Q).bind fun i₁ =>
    (Encl.mulR qT qT Q).bind fun m₂ =>
    (Encl.mulR m₂ qT Q).bind fun m₃ =>
    (m₃.inv Q).bind fun i₂ =>
    (Encl.mulR q q Q).bind fun r₂ =>
    (Encl.mulR r₂ q Q).bind fun r₃ =>
    (r₃.inv Q).bind fun i₃ =>
    (Encl.mulR (Encl.const false 25 4) i₁ Q).bind fun a₁ =>
    (Encl.mulR (Encl.const false 1 32) i₂ Q).bind fun a₂ =>
    (Encl.mulR (Encl.const false 13 10) i₃ Q).bind fun a₃ =>
    (Encl.addR a₁ a₂ Q).bind fun s₁ =>
    Encl.addR s₁ a₃ Q
  else none

def errBound (tn td W : Nat) : Option Encl := errBoundWith tn td (dyadic W)

def errBound₁With (tn td Q : Nat) : Option Encl :=
  if Nat.ble 1 tn && Nat.ble 1 td then
    (tDivTwoPi tn td Q).bind fun T =>
    (T.sqrt Q).bind fun s =>
    (s.sqrt Q).bind fun q =>
    (Encl.mulR q T Q).bind fun qT =>
    (qT.inv Q).bind fun i₁ =>
    (Encl.mulR qT qT Q).bind fun m₂ =>
    (Encl.mulR m₂ qT Q).bind fun m₃ =>
    (m₃.inv Q).bind fun i₂ =>
    (Encl.mulR (Encl.const false 25 4) i₁ Q).bind fun a₁ =>
    (Encl.mulR (Encl.const false 1 32) i₂ Q).bind fun a₂ =>
    Encl.addR a₁ a₂ Q
  else none

def errBound₁ (tn td W : Nat) : Option Encl := errBound₁With tn td (dyadic W)

def corrF (tab : TermTable) (H TP P : Fx) : Option Fx :=
  (Fx.cosSinT tab.Q H tab.trig (Fx.mul tab.Q TP P)).bind fun CS =>
  (Fx.inv tab.Q CS.1).bind fun iC =>
  (Fx.cosSinT tab.Q H tab.trig (Fx.mul tab.Q TP
    (Fx.sub (Fx.sub (Fx.mul tab.Q P P) P) (Fx.ofRat false 1 16 tab.Q)))).map fun cs =>
  Fx.mulExact tab.Q iC cs.1

def signPow (ν : Nat) (X : Fx) : Fx := if ν % 2 == 1 then Fx.neg X else X

def approx₀FWith (tab : TermTable) (tn td W ν : Nat) (H TP ITP lp : Fx) : Option Fx :=
  (thetaF tn td W tab.Q (thetaConsts tn td) H lp).bind fun θ =>
  (mainSumF θ tn td tab W ν).bind fun S =>
  (Fx.sqrt tab.Q (Fx.mul tab.Q (Fx.ofRat false tn td tab.Q) ITP)).bind fun sqT =>
  (Fx.sqrt tab.Q sqT).bind fun q =>
  (Fx.inv tab.Q q).bind fun iq =>
  (corrF tab H TP (Fx.sub sqT (Fx.ofInt tab.Q ν))).map fun ψ =>
  Fx.sub (Fx.add S S) (Fx.mul tab.Q (signPow ν iq) ψ)

def approx₀F (tab : TermTable) (tn td W : Nat) : Option Encl :=
  if endpointPos tn td then
    (cutoff tn td).bind fun ν =>
    tab.H.bind fun H => tab.tp.bind fun TP => tab.itp.bind fun ITP => tab.logPiF.bind fun lp =>
    (approx₀FWith tab tn td W ν H TP ITP lp).map (Fx.toEncl tab.Q)
  else none

end Native
