import Psi094.Direct.Anchor

namespace Psi094.Direct
open Buthe.Opt.OSFFTSincTabQ48 (evalWeights26Q48 evalWeights26Q48_len
  evalWeights26Q48_spec EPS_WEIGHT_TAB48)
open Complex Real Finset MeasureTheory Filter Set Topology Native Enclosure Zeta.RiemannSiegel
open Buthe Buthe.StageTwo Buthe.StageTwo.FastStage2 Buthe.StageTwo.Opt
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSV4 Buthe.StageTwo.Opt.OSV5P3 Buthe.StageTwo.Opt.OSV53P3 Buthe.StageTwo.Opt.OSV53Bridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge Buthe.Opt.Stage2TopWindowGlue
open Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage2ClosedWindowDemo
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd
open scoped Real

set_option maxHeartbeats 400000

private lemma expI_sub_norm_le_abs (a b : ℝ) : ‖expI a - expI b‖ ≤ |a - b| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (I * (x : ℂ)))
      (I * Complex.exp (I * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => I * (x : ℂ)) I t := by simpa using h1.const_mul I
    simpa [mul_comm] using h2.cexp
  have hbd : ∀ t : ℝ, ‖I * Complex.exp (I * (t : ℂ))‖ ≤ (1 : ℝ) := fun t => by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Complex.exp (I * (x : ℂ))) (s := Set.univ) (C := (1 : ℝ))
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hbd t) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [expI, Real.norm_eq_abs] using h

private lemma nat_div_real_sub_le (a b : Nat) (hb : 0 < b) :
    |((Nat.div a b : Nat) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 : (Nat.div a b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : a < (Nat.div a b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) hb; rw [Nat.add_mul, Nat.one_mul]; exact this
  have h1R : ((Nat.div a b : Nat) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have h2R : (a : ℝ) < (((Nat.div a b : Nat) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor
  · have : (a : ℝ) / (b : ℝ) < ((Nat.div a b : Nat) : ℝ) + 1 := (div_lt_iff₀ hbR).mpr h2R
    linarith
  · have : ((Nat.div a b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbR).mpr h1R
    linarith



/-! ### 5. Pure-`Nat` Per-Endpoint & Per-Bracket Tabulated Sinc Verifiers (`< 10 ms/zero`!) -/

section TabSincVerifier

/-- Compact pure-`Nat` certificate for ONE tabulated 26-pt Gaussian-sinc zero bracket!
    Notice ZERO weights (`wLo`/`wHi`), ZERO rotations (`rotLo`/`rotHi`), and ZERO RS corrections
    (`corrLo`/`corrHi`) need to be stored: all are computed on the fly in pure `Nat` (`~3–8 ms/zero`)! -/
structure SincTabBracket where
  pLo : Nat
  pHi : Nat
  uFloorLo : Nat
  uFloorHi : Nat
  mStartLo : Nat
  mStartHi : Nat
  sGridLo : List CN48
  sGridHi : List CN48
  errBound48 : Nat
  initNeg : Bool
  deriving Inhabited

/-- Pure-`Nat` helper: `|n48Val x| * Q48` in `Nat`. -/
@[inline] def n48Abs48 (x : Nat) : Nat :=
  if Nat.blt x B48 then Nat.sub B48 x else Nat.sub x B48

/-- Pure-`Nat` upper bound `∑ (|s.re| + |s.im|)` in Q48 units, plus `∑ |w|`, plus `∑ (|s.re|+|s.im|) * |w|`. -/
def sumNormStats48 : List CN48 → List Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [], _, sumS, sumW, sumProd => (sumS, sumW, sumProd)
  | s :: ss, w :: ws, sumS, sumW, sumProd =>
    let sAbs := Nat.add (n48Abs48 s.re) (n48Abs48 s.im)
    let wAbs := n48Abs48 w
    let prod := Nat.add (Nat.shiftRight (Nat.mul sAbs wAbs) 48) 1
    sumNormStats48 ss ws (Nat.add sumS sAbs) (Nat.add sumW wAbs) (Nat.add sumProd prod)
  | _, _, sumS, sumW, sumProd => (sumS, sumW, sumProd)

/-- Ultra-fast pure-`Nat` 26-pt Gaussian-sinc endpoint verifier driven by a pre-verified
    `SincWindowAnchor`: ZERO `F128` calls, ZERO `cosSin128`, ZERO `expNeg128`, ZERO `thetaApprox128`! -/
def checkSincTabQ48Endpoint (wa : SincWindowAnchor) (pNum uFloor mStart : Nat)
    (sGrid : List CN48) (errBound48 : Nat) (wantNeg : Bool) : Bool :=
  (Nat.ble wa.pLoWin pNum && Nat.ble pNum wa.pHiWin &&
   Nat.ble 12 uFloor && (mStart == Nat.sub (Nat.add uFloor 1) 13) &&
   (sGrid.length == 26)) &&
  let pShift := Nat.shiftLeft pNum wa.tShift
  let t0Den := Nat.mul wa.t0Num wa.den
  let hDen := Nat.mul wa.hNum wa.den
  Nat.ble t0Den pShift &&
  let diff := Nat.sub pShift t0Den
  let loU := Nat.mul uFloor hDen
  let hiU := Nat.mul (Nat.add uFloor 1) hDen
  (Nat.ble loU diff && Nat.blt diff hiU) &&
  let remU := Nat.sub diff loU
  let uFrac48 := Nat.div (Nat.shiftLeft remU 48) hDen
  let wGrid := evalWeights26Q48 uFrac48
  let dp := Nat.sub pNum wa.pLoWin
  let rot := cosSinTurns48 (evalTurns96 wa dp)
  let p96 := evalP96 wa dp
  opt1Bind (Psi094.Quarter.safe p96) fun corrRaw =>
    let tnqN48 := if wa.ν % 2 == 0 then Nat.sub B48 wa.tNegQuarter48 else Nat.add B48 wa.tNegQuarter48
    let corrTerm := n48Mul tnqN48 corrRaw
    let corrAbs48 := n48Abs48 corrTerm
    let corrRawAbs48 := n48Abs48 corrRaw
    let sHat := evalSincSum48 sGrid wGrid
    let sHatAbs48 := Nat.add (n48Abs48 sHat.re) (n48Abs48 sHat.im)
    let stats := sumNormStats48 sGrid wGrid 0 0 0
    let sumS48 := stats.1
    let sumW48 := stats.2.1
    let sumProd48 := stats.2.2
    let rotErr48 := Nat.add wa.phiErr48 137
    (Nat.ble (Nat.add sumProd48 26) (Nat.mul 2000 Q48) &&
     Nat.ble sHatAbs48 (Nat.mul 1000 Q48) &&
     Nat.ble rotErr48 (Nat.div Q48 20) &&
     Nat.ble corrAbs48 (Nat.mul 10 Q48) &&
     Nat.ble corrRawAbs48 (Nat.mul 100 Q48)) &&
    let sumPhi48 := Nat.add sumW48 (Nat.mul 26 EPS_WEIGHT_TAB48)
    let tGrid := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 wa.epsGrid48) sumPhi48) 48) 2
    let tWeight := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) sumS48) 48) 110
    let tTrunc := Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2
    let tRot := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 rotErr48) sHatAbs48) 48) 2
    let epsCorr48 :=
      Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add corrRawAbs48 (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1
    let tRS := Nat.add epsCorr48 wa.errRS0_48
    let totErr := Nat.add (Nat.add (Nat.add (Nat.add tGrid tWeight) tTrunc) tRot) tRS
    Nat.ble totErr errBound48 &&
      checkSincEndpoint48 sGrid wGrid rot corrTerm errBound48 wantNeg

/-- Ultra-fast pure-`Nat` 26-pt Gaussian-sinc bracket verifier (`checkSincTabQ48Endpoint` × 2)! -/
def checkSincTabQ48Bracket (wa : SincWindowAnchor) (b : SincTabBracket) : Bool :=
  Nat.ble b.pLo b.pHi &&
    checkSincTabQ48Endpoint wa b.pLo b.uFloorLo b.mStartLo b.sGridLo b.errBound48 b.initNeg &&
    checkSincTabQ48Endpoint wa b.pHi b.uFloorHi b.mStartHi b.sGridHi b.errBound48 (!b.initNeg)

end TabSincVerifier

section TabSincSound

private lemma n48Abs48_val (x : Nat) : |n48Val x| = (n48Abs48 x : ℝ) / Q48R := by
  unfold n48Val B48R n48Abs48
  rw [abs_div, abs_of_pos Q48R_pos]
  by_cases h : x < B48
  · rw [Nat.blt_eq.mpr h, ite_eq_left_iff.mpr (by intro h'; exact absurd rfl h'), nat_sub_eq, Nat.cast_sub h.le,
      abs_of_neg (by linarith [show (x : ℝ) < (B48 : ℝ) by exact_mod_cast h])]; ring
  · have hge : B48 ≤ x := Nat.le_of_not_lt h
    rw [Bool.eq_false_iff.mpr (fun hc => h (Nat.blt_eq.mp hc)), ite_eq_right_iff.mpr (by intro h'; cases h'),
      nat_sub_eq, Nat.cast_sub hge,
      abs_of_nonneg (by linarith [show (B48 : ℝ) ≤ (x : ℝ) by exact_mod_cast hge])]

private lemma cn48_norm_le_abs48 (z : CN48) :
    ‖cn48Val z‖ ≤ ((Nat.add (n48Abs48 z.re) (n48Abs48 z.im) : Nat) : ℝ) / Q48R := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (cn48Val z)
  rw [cn48Val_re, cn48Val_im, n48Abs48_val, n48Abs48_val, ← add_div] at h1
  simpa [nat_add_eq, Nat.cast_add] using h1

private lemma sumNormStats48_spec :
    ∀ (ss : List CN48) (ws : List Nat) (aS aW aP : Nat) (hlen : ss.length = ws.length),
      let res := sumNormStats48 ss ws aS aW aP
      (aS : ℝ) / Q48R + (∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖) ≤ (res.1 : ℝ) / Q48R ∧
      (aW : ℝ) / Q48R + (∑ j : Fin ws.length, |n48Val (ws[j.1]'j.2)|) ≤ (res.2.1 : ℝ) / Q48R ∧
      (aP : ℝ) / Q48R + (∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖ * |n48Val (ws[j.1]'(hlen ▸ j.2))|) ≤
        (res.2.2 : ℝ) / Q48R
  | [], [], aS, aW, aP, _ => by simp [sumNormStats48]
  | s :: ss, w :: ws, aS, aW, aP, hlen => by
    have hlen' : ss.length = ws.length := by simpa using hlen
    set sAbs := Nat.add (n48Abs48 s.re) (n48Abs48 s.im)
    set wAbs := n48Abs48 w
    set prod := Nat.add (Nat.shiftRight (Nat.mul sAbs wAbs) 48) 1
    have ih := sumNormStats48_spec ss ws (Nat.add aS sAbs) (Nat.add aW wAbs) (Nat.add aP prod) hlen'
    have hS : ‖cn48Val s‖ ≤ (sAbs : ℝ) / Q48R := cn48_norm_le_abs48 s
    have hW : |n48Val w| = (wAbs : ℝ) / Q48R := n48Abs48_val w
    have hP : ‖cn48Val s‖ * |n48Val w| ≤ (prod : ℝ) / Q48R := by
      have hm := mul_le_mul hS (le_of_eq hW) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)
      have hsh := abs_nat_shiftRight_sub_le (Nat.mul sAbs wAbs) 48
      have hlo : ((Nat.mul sAbs wAbs : Nat) : ℝ) / ((2 ^ 48 : Nat) : ℝ) ≤ (prod : ℝ) := by
        dsimp only [prod]; rw [nat_add_eq, Nat.cast_add, Nat.cast_one]; linarith [(abs_le.mp hsh).1]
      have hq : ((2 ^ 48 : Nat) : ℝ) = Q48R := rfl
      refine hm.trans ?_
      rw [div_mul_div_comm, ← Nat.cast_mul, ← hq, ← div_div]
      exact div_le_div_of_nonneg_right hlo Q48R_pos.le
    unfold sumNormStats48
    refine ⟨?_, ?_, ?_⟩
    · rw [show (∑ j : Fin (s :: ss).length, ‖cn48Val ((s :: ss)[j.1]'j.2)‖) =
          ‖cn48Val s‖ + ∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖ from
          Fin.sum_univ_succ (n := ss.length) (f := fun j : Fin (ss.length + 1) => ‖cn48Val ((s :: ss)[j.1]'j.2)‖)]
      have h1 : ((Nat.add aS sAbs : Nat) : ℝ) / Q48R = (aS : ℝ) / Q48R + (sAbs : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]
      linarith only [ih.1, hS, h1]
    · rw [show (∑ j : Fin (w :: ws).length, |n48Val ((w :: ws)[j.1]'j.2)|) =
          |n48Val w| + ∑ j : Fin ws.length, |n48Val (ws[j.1]'j.2)| from
          Fin.sum_univ_succ (n := ws.length) (f := fun j : Fin (ws.length + 1) => |n48Val ((w :: ws)[j.1]'j.2)|)]
      have h1 : ((Nat.add aW wAbs : Nat) : ℝ) / Q48R = (aW : ℝ) / Q48R + (wAbs : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]
      linarith only [ih.2.1, hW, h1]
    · rw [show (∑ j : Fin (s :: ss).length, ‖cn48Val ((s :: ss)[j.1]'j.2)‖ * |n48Val ((w :: ws)[j.1]'(hlen ▸ j.2))|) =
          ‖cn48Val s‖ * |n48Val w| + ∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖ * |n48Val (ws[j.1]'(hlen' ▸ j.2))| from
          Fin.sum_univ_succ (n := ss.length) (f := fun j : Fin (ss.length + 1) => ‖cn48Val ((s :: ss)[j.1]'j.2)‖ * |n48Val ((w :: ws)[j.1]'(hlen ▸ j.2))|)]
      have h1 : ((Nat.add aP prod : Nat) : ℝ) / Q48R = (aP : ℝ) / Q48R + (prod : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]
      linarith only [ih.2.2, hP, h1]
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen

private lemma q48_mul_shift_le (a b : Nat) :
    ((a : ℝ) / Q48R) * ((b : ℝ) / Q48R) ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 48) 2 : Nat) : ℝ) / Q48R := by
  have hsh := abs_nat_shiftRight_sub_le (Nat.mul a b) 48
  have hlo : ((Nat.mul a b : Nat) : ℝ) / ((2 ^ 48 : Nat) : ℝ) ≤
      ((Nat.add (Nat.shiftRight (Nat.mul a b) 48) 2 : Nat) : ℝ) := by
    rw [nat_add_eq, Nat.cast_add, Nat.cast_ofNat]; linarith [(abs_le.mp hsh).1]
  rw [div_mul_div_comm, ← Nat.cast_mul, show Q48R = ((2 ^ 48 : Nat) : ℝ) from rfl, ← div_div]
  exact div_le_div_of_nonneg_right hlo Q48R_pos.le

private lemma q48_two_mul_shift_le (a b : Nat) :
    2 * ((a : ℝ) / Q48R) * ((b : ℝ) / Q48R) ≤
      ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 a) b) 48) 2 : Nat) : ℝ) / Q48R := by
  have h := q48_mul_shift_le (Nat.mul 2 a) b
  have hlhs : ((Nat.mul 2 a : Nat) : ℝ) / Q48R * ((b : ℝ) / Q48R) = 2 * ((a : ℝ) / Q48R) * ((b : ℝ) / Q48R) := by
    rw [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]; ring
  rwa [hlhs] at h

private lemma n48Val_signedTnq {ν tnq48 : Nat} (hle : tnq48 ≤ Q48) :
    n48Val (if ν % 2 == 0 then Nat.sub B48 tnq48 else Nat.add B48 tnq48) =
      -((-1 : ℝ) ^ ν) * ((tnq48 : ℝ) / Q48R) := by
  have hBge : tnq48 ≤ B48 := le_trans hle (by unfold Q48 B48; decide)
  by_cases he : ν % 2 = 0
  · have hbeq : (ν % 2 == 0) = true := beq_iff_eq.mpr he
    have hev : Even ν := Nat.even_iff.mpr he
    simp only [hbeq, ↓reduceIte, hev.neg_one_pow]
    unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hBge]; ring
  · have hbeq : (ν % 2 == 0) = false := Bool.eq_false_iff.mpr fun h => he (beq_iff_eq.mp h)
    have hod : Odd ν := Nat.odd_iff.mpr (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hod.neg_one_pow]
    unfold n48Val B48R; rw [nat_add_eq, Nat.cast_add]; ring

/-- **Soundness of `checkSincTabQ48Endpoint`**: discharges `SincEndpointCert` and certifies the
    strict sign of `Zeta.hardyZ (pNum / wa.den)` using ONLY pure-`Nat` arithmetic + `wa.Valid`! -/
theorem checkSincTabQ48Endpoint_sound {wa : SincWindowAnchor}
    {pNum uFloor mStart errBound48 : Nat} {sGrid : List CN48} {wantNeg : Bool}
    (hwa : wa.Valid)
    (hGrid : ∀ (j : Nat) (hj : j < sGrid.length),
      ‖cn48Val (sGrid[j]'hj) -
        centeredMainPoly wa.ν (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
          ((mStart + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R)
    (hok : checkSincTabQ48Endpoint wa pNum uFloor mStart sGrid errBound48 wantNeg = true) :
    if wantNeg then Zeta.hardyZ ((pNum : ℝ) / (wa.den : ℝ)) < 0
    else 0 < Zeta.hardyZ ((pNum : ℝ) / (wa.den : ℝ)) := by
  unfold checkSincTabQ48Endpoint at hok
  obtain ⟨hG, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hG
  obtain ⟨⟨⟨⟨hpLoB, hpHiB⟩, hu12B⟩, hmStartEq⟩, hLenS⟩ := hG
  have hpLo : wa.pLoWin ≤ pNum := Nat.le_of_ble_eq_true hpLoB
  have hpHi : pNum ≤ wa.pHiWin := Nat.le_of_ble_eq_true hpHiB
  have hu12 : 12 ≤ uFloor := Nat.le_of_ble_eq_true hu12B
  obtain ⟨ht0B, hok⟩ := (Bool.and_eq_true _ _).mp hok
  have ht0Le : Nat.mul wa.t0Num wa.den ≤ Nat.shiftLeft pNum wa.tShift := Nat.le_of_ble_eq_true ht0B
  obtain ⟨huRng, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true] at huRng
  have huLoN : uFloor * (wa.hNum * wa.den) ≤ pNum * 2 ^ wa.tShift - wa.t0Num * wa.den := by
    simpa [nat_mul_eq, nat_sub_eq, Nat.shiftLeft_eq] using Nat.le_of_ble_eq_true huRng.1
  have huHiN : pNum * 2 ^ wa.tShift - wa.t0Num * wa.den < (uFloor + 1) * (wa.hNum * wa.den) := by
    simpa [nat_mul_eq, nat_sub_eq, nat_add_eq, Nat.shiftLeft_eq] using Nat.blt_eq.mp huRng.2
  set diff := Nat.sub (Nat.shiftLeft pNum wa.tShift) (Nat.mul wa.t0Num wa.den)
  set hDen := Nat.mul wa.hNum wa.den
  set remU := Nat.sub diff (Nat.mul uFloor hDen)
  set uFrac48 := Nat.div (Nat.shiftLeft remU 48) hDen
  set wGrid := evalWeights26Q48 uFrac48
  set dp := Nat.sub pNum wa.pLoWin
  set rot := cosSinTurns48 (evalTurns96 wa dp)
  set p96 := evalP96 wa dp
  obtain ⟨corrRaw, hcorr, hok⟩ := opt1Bind_true hok
  set tnqN48 := if wa.ν % 2 == 0 then Nat.sub B48 wa.tNegQuarter48 else Nat.add B48 wa.tNegQuarter48
  obtain ⟨hGuards, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true] at hGuards hok
  obtain ⟨⟨⟨⟨hProdB, hsHatB⟩, hRotB⟩, hCorrB⟩, hCorrRawB⟩ := hGuards
  obtain ⟨hBudB, hEndOk⟩ := hok
  -- Set up `t0R`, `hR`, `tR`, `uR`, `⌊uR⌋ = uFloor`, and `uFrac48` error ≤ `1 / Q48R`
  set t0R : ℝ := (wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)
  set hR : ℝ := (wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)
  set tR : ℝ := (pNum : ℝ) / (wa.den : ℝ)
  set uR : ℝ := (tR - t0R) / hR
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have h2sPos : (0 : ℝ) < ((2 ^ wa.tShift : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have hhPos : 0 < hR := div_pos (Nat.cast_pos.mpr hwa.hh1) h2sPos
  have htEq : t0R + uR * hR = tR := by dsimp only [uR]; rw [div_mul_cancel₀ _ hhPos.ne']; ring
  have htLoLe : (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ tR := div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLo) hdenR.le
  have htHiLe : tR ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hpHi) hdenR.le
  have hhDenPos : 0 < hDen := Nat.mul_pos hwa.hh1 hwa.hdenPos
  have huEqFrac : uR = (diff : ℝ) / (hDen : ℝ) := by
    dsimp only [uR, tR, t0R, hR, diff, hDen]
    have ht0Le' : wa.t0Num * wa.den ≤ pNum * 2 ^ wa.tShift := by
      simpa [Nat.shiftLeft_eq, nat_mul_eq] using ht0Le
    simp only [nat_sub_eq, nat_shiftLeft_mul, nat_mul_eq]
    rw [Nat.cast_sub ht0Le']
    simp only [Nat.cast_mul]
    field_simp [hdenR.ne', h2sPos.ne', (Nat.cast_pos.mpr hwa.hh1).ne']
  have huFloorEq : ⌊uR⌋ = (uFloor : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, huEqFrac]
    have h1 : (uFloor : ℝ) * (hDen : ℝ) ≤ (diff : ℝ) := by
      dsimp only [diff, hDen]; simp only [nat_sub_eq, nat_shiftLeft_mul, nat_mul_eq]; exact_mod_cast huLoN
    have h2 : (diff : ℝ) < ((uFloor : ℝ) + 1) * (hDen : ℝ) := by
      dsimp only [diff, hDen]; simp only [nat_sub_eq, nat_shiftLeft_mul, nat_mul_eq]; exact_mod_cast huHiN
    exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hhDenPos)).mpr h1, (div_lt_iff₀ (Nat.cast_pos.mpr hhDenPos)).mpr h2⟩
  have hremLt : remU < hDen := by
    dsimp only [remU, diff, hDen]; simp only [nat_sub_eq, nat_mul_eq, nat_shiftLeft_mul]
    have hadd : uFloor * (wa.hNum * wa.den) + wa.hNum * wa.den = (uFloor + 1) * (wa.hNum * wa.den) := by ring
    exact Nat.sub_lt_left_of_lt_add huLoN (hadd.symm ▸ huHiN)
  have huFracLt : uFrac48 < Q48 := by
    dsimp only [uFrac48]; rw [nat_shiftLeft_mul]
    have hQ48Eq : 2 ^ 48 = Q48 := by unfold Q48; decide
    have hQ48Pos : 0 < Q48 := by unfold Q48; decide
    exact Nat.div_lt_of_lt_mul (by rw [hQ48Eq]; exact Nat.mul_lt_mul_of_pos_right hremLt hQ48Pos)
  have huFracErr : |(uFrac48 : ℝ) / Q48R - (uR - (⌊uR⌋ : ℝ))| ≤ 1 / Q48R := by
    have hfracEq : uR - (⌊uR⌋ : ℝ) = (remU : ℝ) / (hDen : ℝ) := by
      rw [huFloorEq, Int.cast_natCast, huEqFrac]
      dsimp only [remU]
      have hle : Nat.mul uFloor hDen ≤ diff := by
        dsimp only [diff, hDen]; rw [nat_sub_eq, nat_shiftLeft_mul, nat_mul_eq]; exact huLoN
      rw [nat_sub_eq, Nat.cast_sub hle, nat_mul_eq, Nat.cast_mul]; field_simp [(Nat.cast_pos.mpr hhDenPos).ne']
    rw [hfracEq]
    have hdiv := nat_div_real_sub_le (Nat.shiftLeft remU 48) hDen hhDenPos
    have hsp : (uFrac48 : ℝ) / Q48R - (remU : ℝ) / (hDen : ℝ) =
        (((uFrac48 : Nat) : ℝ) - ((Nat.shiftLeft remU 48 : Nat) : ℝ) / (hDen : ℝ)) / Q48R := by
      rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 48 : Nat) : ℝ) = Q48R from rfl]
      field_simp [Q48R_pos.ne', (Nat.cast_pos.mpr hhDenPos).ne']
    rw [hsp, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hdiv Q48R_pos.le
  -- Discharge `SincEndpointCert` cleanly using `evalWeights26Q48_spec`, `hwa`, `Psi094.Quarter.safe_spec`!
  have hLenW : wGrid.length = 26 := evalWeights26Q48_len uFrac48
  have hIdxEq : ∀ j : Nat, ((mStart + j : Nat) : ℝ) = (stencilIdx 13 uR j : ℝ) := by
    intro j; simp only [stencilIdx, huFloorEq]
    have : (mStart + j : ℤ) = (uFloor : ℤ) - 13 + 1 + (j : ℤ) := by
      rw [hmStartEq, nat_sub_eq, nat_add_eq]; omega
    exact_mod_cast this
  have hWAcc := evalWeights26Q48_spec huFracLt huFracErr
  have hStats := sumNormStats48_spec sGrid wGrid 0 0 0 (by rw [hLenS, hLenW])
  simp only [Nat.cast_zero, zero_div, zero_add] at hStats
  -- Correction error bound via `Psi094.Quarter.safe_spec` + `n48Mul_approx` + `hwa.hTnq`
  have hpRng : 0 ≤ Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) ∧
      Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) ≤ 1 := by
    have hfl := hwa.hFloor tR htLoLe htHiLe
    rw [← hfl]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _)),
      by linarith [Nat.lt_floor_add_one (Real.sqrt (tR / (2 * Real.pi)))]⟩
  have hcorrRawSpec := Psi094.Quarter.safe_spec hpRng.1 hpRng.2 (hwa.hP96 pNum hpLo hpHi) hcorr
  have htnqVal : n48Val tnqN48 = -((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R) :=
    n48Val_signedTnq hwa.hTnqLe
  have htnqLe1 : |n48Val tnqN48| ≤ 1 := by
    rw [htnqVal, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le), div_le_one Q48R_pos]
    exact_mod_cast hwa.hTnqLe
  have hcorrRawBd : |n48Val corrRaw| ≤ 100 := by
    rw [n48Abs48_val, div_le_iff₀ Q48R_pos]
    have h := Nat.le_of_ble_eq_true hCorrRawB
    have : (n48Abs48 corrRaw : ℝ) ≤ (Nat.mul 100 Q48 : Nat) := Nat.cast_le.mpr h
    simpa [nat_mul_eq, Q48R] using this
  have hmulCorr : |n48Val (n48Mul tnqN48 corrRaw) -
      (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw| ≤ 1 / Q48R := by
    have hm := n48Mul_approx (n48Mul_noUnder_of_abs (x := tnqN48) (y := corrRaw)
      (by nlinarith only [htnqLe1, hcorrRawBd, abs_nonneg (n48Val tnqN48), abs_nonneg (n48Val corrRaw)]))
    rwa [htnqVal] at hm
  set pR : ℝ := Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ)
  have hcorrErr : |n48Val (n48Mul tnqN48 corrRaw) - rsCorrTerm wa.ν tR| ≤
      ((Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1 : Nat) : ℝ) / Q48R := by
    have hrsEq : rsCorrTerm wa.ν tR = (-((-1 : ℝ) ^ wa.ν)) * (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * correction pR := by
      unfold rsCorrTerm; dsimp only [pR]; ring
    rw [hrsEq]
    have hsp : n48Val (n48Mul tnqN48 corrRaw) - (-((-1 : ℝ) ^ wa.ν)) * (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * correction pR =
        (n48Val (n48Mul tnqN48 corrRaw) - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw) +
        (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)) +
        (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) * correction pR) := by ring
    rw [hsp]
    have htri := (abs_add_le
      ((n48Val (n48Mul tnqN48 corrRaw) - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw) +
       (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)))
      ((-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) * correction pR))).trans
      (add_le_add (abs_add_le
        (n48Val (n48Mul tnqN48 corrRaw) - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw)
        ((-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)))) le_rfl)
    have hsgn : |-((-1 : ℝ) ^ wa.ν)| = 1 := by rw [abs_neg, abs_pow, abs_neg, abs_one, one_pow]
    simp only [abs_mul, hsgn, one_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)] at htri
    have hcpAbs : |correction pR| ≤ ((Nat.add (n48Abs48 corrRaw) (1 <<< 28) : Nat) : ℝ) / Q48R := by
      have h1 := abs_sub_abs_le_abs_sub (correction pR) (n48Val corrRaw)
      rw [abs_sub_comm] at hcorrRawSpec
      rw [n48Abs48_val] at h1
      have h2 : ((Nat.add (n48Abs48 corrRaw) (1 <<< 28) : Nat) : ℝ) / Q48R =
          (n48Abs48 corrRaw : ℝ) / Q48R + ((2 ^ 28 : Nat) : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]; norm_num
      linarith
    have hm1 : ((wa.tNegQuarter48 : ℝ) / Q48R) * |n48Val corrRaw - correction pR| ≤
        ((Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2 : Nat) : ℝ) / Q48R := by
      have ha := mul_le_mul_of_nonneg_left hcorrRawSpec (div_nonneg (Nat.cast_nonneg wa.tNegQuarter48) Q48R_pos.le)
      have hb : ((wa.tNegQuarter48 : ℝ) / Q48R) * (((2 ^ 28 : Nat) : ℝ) / Q48R) ≤
          ((Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2 : Nat) : ℝ) / Q48R := by
        convert q48_mul_shift_le wa.tNegQuarter48 (1 <<< 28) using 3
      exact ha.trans hb
    have hm2 : |(wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))| * |correction pR| ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2 : Nat) : ℝ) / Q48R := by
      have ha := mul_le_mul (hwa.hTnq tR htLoLe htHiLe) hcpAbs (abs_nonneg _)
        (div_nonneg (Nat.cast_nonneg wa.tNegQuarterErr48) Q48R_pos.le)
      rw [mul_comm ((wa.tNegQuarterErr48 : ℝ) / Q48R)] at ha
      exact ha.trans (q48_mul_shift_le (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48)
    set e1 := Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2
    set e2 := Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2
    have hesp : ((Nat.add (Nat.add e1 e2) 1 : Nat) : ℝ) / Q48R = (e1 : ℝ) / Q48R + (e2 : ℝ) / Q48R + 1 / Q48R := by
      simp only [nat_add_eq, Nat.cast_add, Nat.cast_one, add_div]
    linarith only [htri, hmulCorr, hm1, hm2, hesp]
  -- Assemble `SincEndpointCert` and conclude via `checkSincEndpoint48_sound`!
  set stats := sumNormStats48 sGrid wGrid 0 0 0
  have hProdBd : listProdNorm sGrid wGrid + ((2 * 13 : Nat) : ℝ) / Q48R ≤ 2000 := by
    rw [listProdNorm_eq_sum sGrid wGrid (by rw [hLenS, hLenW])]
    have hle := Nat.le_of_ble_eq_true hProdB
    have hleR : ((Nat.add stats.2.2 26 : Nat) : ℝ) / Q48R ≤ 2000 := by
      rw [div_le_iff₀ Q48R_pos]; have : (Nat.add stats.2.2 26 : ℝ) ≤ (Nat.mul 2000 Q48 : Nat) := Nat.cast_le.mpr hle
      simpa [nat_mul_eq, Q48R] using this
    simp only [nat_add_eq, Nat.cast_add, add_div] at hleR
    have h26 : ((2 * 13 : Nat) : ℝ) = ((26 : Nat) : ℝ) := by norm_num
    rw [h26]; linarith only [hStats.2.2, hleR]
  have hsHatBd : ‖cn48Val (evalSincSum48 sGrid wGrid)‖ ≤ 1000 := by
    have hle := Nat.le_of_ble_eq_true hsHatB
    have hleR : ((Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im) : Nat) : ℝ) / Q48R ≤ 1000 := by
      rw [div_le_iff₀ Q48R_pos]
      have : ((Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im) : Nat) : ℝ) ≤ (Nat.mul 1000 Q48 : Nat) := Nat.cast_le.mpr hle
      simpa [nat_mul_eq, Q48R] using this
    exact (cn48_norm_le_abs48 _).trans hleR
  have hRotAcc := hwa.hRot pNum hpLo hpHi
  have hRotNorm : ‖cn48Val rot‖ ≤ 1.05 := by
    have hle := Nat.le_of_ble_eq_true hRotB
    have hleR : ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R ≤ 1 / 20 := by
      have h20 : (wa.phiErr48 + 137) * 20 ≤ Q48 :=
        le_trans (Nat.mul_le_mul_right 20 hle) (Nat.div_mul_le_self Q48 20)
      have h20R : ((wa.phiErr48 + 137 : Nat) : ℝ) * 20 ≤ Q48R := by
        have := Nat.cast_le (α := ℝ).mpr h20
        rwa [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [div_le_iff₀ Q48R_pos, show (1 / 20 : ℝ) * Q48R = Q48R / 20 by ring,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
      exact h20R
    have htri := norm_add_le (expI (sincTargetPhase wa.ν tR)) (cn48Val rot - expI (sincTargetPhase wa.ν tR))
    rw [add_sub_cancel, norm_expI] at htri
    have h105 : (1 : ℝ) + 1 / 20 = 1.05 := by norm_num
    linarith only [htri, hRotAcc, hleR, h105]
  have hCorrNorm : |n48Val (n48Mul tnqN48 corrRaw)| ≤ 10 := by
    rw [n48Abs48_val, div_le_iff₀ Q48R_pos]
    have h := Nat.le_of_ble_eq_true hCorrB
    have : (n48Abs48 (n48Mul tnqN48 corrRaw) : ℝ) ≤ (Nat.mul 10 Q48 : Nat) := Nat.cast_le.mpr h
    simpa [nat_mul_eq, Q48R] using this
  have hSumPhi : ∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))| ≤
      ((Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48) : Nat) : ℝ) / Q48R := by
    have hbij : ∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))| =
        ∑ j : Fin 26, |gaussSinc (212 / 100) (uR - (stencilIdx 13 uR j.1 : ℝ))| := by
      symm
      refine Finset.sum_nbij (fun j : Fin 26 => stencilIdx 13 uR j.1) ?_ ?_ ?_ ?_
      · intro j _; simp only [stencilSet, stencilIdx, Finset.mem_Icc]; omega
      · intro a _ b _ h; simp only [stencilIdx] at h; exact Fin.ext (by omega)
      · intro k hk; simp only [Finset.mem_coe, stencilSet, Finset.mem_Icc] at hk
        refine ⟨⟨(k - (⌊uR⌋ - 13 + 1)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [stencilIdx]; omega
      · intro _ _; rfl
    rw [hbij]
    have hle : ∑ j : Fin 26, |gaussSinc (212 / 100) (uR - (stencilIdx 13 uR j.1 : ℝ))| ≤
        ∑ j : Fin 26, (|n48Val (wGrid[j.1]'(hLenW.symm ▸ j.2))| + (EPS_WEIGHT_TAB48 : ℝ) / Q48R) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := abs_sub_abs_le_abs_sub (gaussSinc (212 / 100) (uR - (stencilIdx 13 uR j.1 : ℝ)))
        (n48Val (wGrid[j.1]'(hLenW.symm ▸ j.2)))
      have h2 := hWAcc j.1 j.2; rw [abs_sub_comm] at h2; linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
    have hrewW : ∑ j : Fin 26, |n48Val (wGrid[j.1]'(hLenW.symm ▸ j.2))| =
        ∑ j : Fin wGrid.length, |n48Val (wGrid[j.1]'j.2)| :=
      Finset.sum_nbij (fun j : Fin 26 => ⟨j.1, hLenW.symm ▸ j.2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, hLenW ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hrewW] at hle
    have hsplit : ((Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48) : Nat) : ℝ) / Q48R =
        (stats.2.1 : ℝ) / Q48R + 26 * ((EPS_WEIGHT_TAB48 : ℝ) / Q48R) := by
      rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
    linarith [hStats.2.1]
  have hSumS : ∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖ ≤ (stats.1 : ℝ) / Q48R := by
    have hrewS : ∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖ =
        ∑ j : Fin sGrid.length, ‖cn48Val (sGrid[j.1]'j.2)‖ :=
      Finset.sum_nbij (fun j : Fin (2 * 13) => ⟨j.1, hLenS.symm ▸ j.2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by change j.1 < 26; rw [← hLenS]; exact j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hrewS]; exact hStats.1
  have hTrunc : 2 * Real.sqrt (wa.ν : ℝ) * (sincAliasErr (212 / 100) (45 / 100) + sincTruncErr 13 (212 / 100)) < 120 / 10000000 :=
    Psi094.Stage2.trunc_80000 hwa.hνMax
  have hRem :
      2 * ((wa.epsGrid48 : ℝ) / Q48R) * (∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))|) +
      (2 * (((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
        (4 * (13 : ℝ)) / Q48R) + 4 / Q48R) +
      2 * (120 / 10000000 : ℝ) +
      2 * (((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R) * ‖cn48Val (evalSincSum48 sGrid wGrid)‖ +
      (((Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1 : Nat) : ℝ) / Q48R + hardyZErrorBoundRS₀ tR) ≤ (errBound48 : ℝ) / Q48R := by
    have h1 : 2 * ((wa.epsGrid48 : ℝ) / Q48R) * (∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))|) ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 wa.epsGrid48) (Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48))) 48) 2 : Nat) : ℝ) / Q48R :=
      (mul_le_mul_of_nonneg_left hSumPhi (by positivity)).trans
        (q48_two_mul_shift_le wa.epsGrid48 (Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48)))
    have h2 : 2 * (((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
          (4 * (13 : ℝ)) / Q48R) + 4 / Q48R ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) stats.1) 48) 110 : Nat) : ℝ) / Q48R := by
      have ha := (mul_le_mul_of_nonneg_left hSumS (show (0 : ℝ) ≤ 2 * ((EPS_WEIGHT_TAB48 : ℝ) / Q48R) by positivity)).trans
        (q48_two_mul_shift_le EPS_WEIGHT_TAB48 stats.1)
      have h110 : ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) stats.1) 48) 110 : Nat) : ℝ) / Q48R =
          ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) stats.1) 48) 2 : Nat) : ℝ) / Q48R + 108 / Q48R := by
        simp only [nat_add_eq, Nat.cast_add, Nat.cast_ofNat, add_div]; ring
      have halg : 2 * (((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
            (4 * (13 : ℝ)) / Q48R) + 4 / Q48R =
          2 * ((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) + 108 / Q48R := by ring
      linarith only [ha, h110, halg]
    have h3 : 2 * (120 / 10000000 : ℝ) ≤ ((Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2 : Nat) : ℝ) / Q48R := by
      have hlt := Nat.lt_div_mul_add (a := Nat.mul 240 Q48) (by decide : 0 < 10000000)
      have hnat : Nat.mul 240 Q48 ≤ (Nat.div (Nat.mul 240 Q48) 10000000 + 2) * 10000000 := by
        rw [Nat.add_mul]
        exact le_trans hlt.le (Nat.add_le_add_left (by decide : 10000000 ≤ 2 * 10000000) _)
      have hleR : (240 : ℝ) * Q48R ≤ ((Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2 : Nat) : ℝ) * 10000000 := by
        have := Nat.cast_le (α := ℝ).mpr hnat
        simpa only [nat_mul_eq, nat_add_eq, Nat.cast_mul, Nat.cast_ofNat, show (Q48 : ℝ) = Q48R from rfl] using this
      calc 2 * (120 / 10000000 : ℝ) = 240 / 10000000 := by norm_num
        _ ≤ ((Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2 : Nat) : ℝ) / Q48R := by
          rw [div_le_div_iff₀ (by norm_num) Q48R_pos]; exact hleR
    have h4 : 2 * (((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R) * ‖cn48Val (evalSincSum48 sGrid wGrid)‖ ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
          (Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im))) 48) 2 : Nat) : ℝ) / Q48R :=
      (mul_le_mul_of_nonneg_left (cn48_norm_le_abs48 (evalSincSum48 sGrid wGrid))
        (show (0 : ℝ) ≤ 2 * (((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R) by positivity)).trans
        (q48_two_mul_shift_le (Nat.add wa.phiErr48 137)
          (Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im)))
    have h5 := hwa.hErrRS0 tR htLoLe htHiLe
    set tGridN := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 wa.epsGrid48) (Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48))) 48) 2
    set tWeightN := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) stats.1) 48) 110
    set tTruncN := Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2
    set tRotN := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
      (Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im))) 48) 2
    set epsCorrN := Nat.add (Nat.add
      (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
      (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2)) 1
    have hBudR : ((Nat.add (Nat.add (Nat.add (Nat.add tGridN tWeightN) tTruncN) tRotN)
        (Nat.add epsCorrN wa.errRS0_48) : Nat) : ℝ) / Q48R ≤ (errBound48 : ℝ) / Q48R :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hBudB)) Q48R_pos.le
    have hBudSp : ((Nat.add (Nat.add (Nat.add (Nat.add tGridN tWeightN) tTruncN) tRotN)
        (Nat.add epsCorrN wa.errRS0_48) : Nat) : ℝ) / Q48R =
        (tGridN : ℝ) / Q48R + (tWeightN : ℝ) / Q48R + (tTruncN : ℝ) / Q48R +
        (tRotN : ℝ) / Q48R + (epsCorrN : ℝ) / Q48R + (wa.errRS0_48 : ℝ) / Q48R := by
      simp only [nat_add_eq, Nat.cast_add, add_div]; ring
    linarith only [h1, h2, h3, h4, h5, hBudR, hBudSp]
  have hCert : SincEndpointCert wa.ν 13 (212 / 100) hR (45 / 100) t0R uR sGrid wGrid rot
      (n48Mul tnqN48 corrRaw) errBound48 := {
    hν := hwa.hν1
    hRs := by decide
    hLenS := hLenS
    hLenW := hLenW
    hσ := by norm_num
    hh := hhPos
    hg := by norm_num
    hNyq := hwa.hNyq
    hT16 := by rw [htEq]; exact hwa.hT16 tR htLoLe htHiLe
    hFloor := by rw [htEq]; exact hwa.hFloor tR htLoLe htHiLe
    hProdBd := hProdBd
    hsHatBd := hsHatBd
    hRotNorm := hRotNorm
    hCorrNorm := hCorrNorm
    epsGrid := (wa.epsGrid48 : ℝ) / Q48R
    epsWeight := (EPS_WEIGHT_TAB48 : ℝ) / Q48R
    epsRot := ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R
    epsCorr := ((Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1 : Nat) : ℝ) / Q48R
    hEpsGridNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    hEpsWeightNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    hEpsRotNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    hEpsCorrNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    hGridAcc := fun j hj => by rw [← hIdxEq j]; exact hGrid j (hLenS.symm ▸ hj)
    hWeightAcc := fun j hj => hWAcc j hj
    hRotAcc := by rw [htEq]; exact hRotAcc
    hCorrAcc := by rw [htEq]; exact hcorrErr
    hBudget := budget_of_truncCap hLenS hTrunc (by rw [htEq]; exact hRem)
  }
  have hs := checkSincEndpoint48_sound hCert hEndOk
  rwa [htEq] at hs

/-- **Soundness of `checkSincTabQ48Bracket`**: yields a genuine critical-line zero inside
    `(b.pLo / wa.den, b.pHi / wa.den)` using ONLY pure-`Nat` TabQ48 verification! -/
theorem checkSincTabQ48Bracket_zero {wa : SincWindowAnchor} {b : SincTabBracket}
    (hwa : wa.Valid)
    (hGridLo : ∀ (j : Nat) (hj : j < b.sGridLo.length),
      ‖cn48Val (b.sGridLo[j]'hj) -
        centeredMainPoly wa.ν (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
          ((b.mStartLo + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R)
    (hGridHi : ∀ (j : Nat) (hj : j < b.sGridHi.length),
      ‖cn48Val (b.sGridHi[j]'hj) -
        centeredMainPoly wa.ν (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
          ((b.mStartHi + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R)
    (hok : checkSincTabQ48Bracket wa b = true) :
    ∃ t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  unfold checkSincTabQ48Bracket at hok
  simp only [Bool.and_eq_true] at hok
  have hleN : b.pLo ≤ b.pHi := Nat.le_of_ble_eq_true hok.1.1
  have hSignLo := checkSincTabQ48Endpoint_sound hwa hGridLo hok.1.2
  have hSignHi := checkSincTabQ48Endpoint_sound hwa hGridHi hok.2
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have hle : (b.pLo : ℝ) / (wa.den : ℝ) ≤ (b.pHi : ℝ) / (wa.den : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hleN) hdenR.le
  -- `b.pLo / wa.den > 0` from `wa.pLoWin ≤ b.pLo` and `hwa.hT16`
  have hpLoWin : wa.pLoWin ≤ b.pLo := by
    have h1 := hok.1.2
    unfold checkSincTabQ48Endpoint at h1
    obtain ⟨hG, _⟩ := (Bool.and_eq_true _ _).mp h1
    simp only [Bool.and_eq_true] at hG
    exact Nat.le_of_ble_eq_true hG.1.1.1.1
  have hloPos : 0 < (b.pLo : ℝ) / (wa.den : ℝ) := by
    have h16 := hwa.hT16 ((wa.pLoWin : ℝ) / (wa.den : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwa.hWinOrd) hdenR.le)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hposW : 0 < (wa.pLoWin : ℝ) / (wa.den : ℝ) := by linarith [(le_div_iff₀ h2pi).mp h16]
    exact lt_of_lt_of_le hposW (div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLoWin) hdenR.le)
  have hprod : Zeta.hardyZ ((b.pLo : ℝ) / (wa.den : ℝ)) * Zeta.hardyZ ((b.pHi : ℝ) / (wa.den : ℝ)) < 0 := by
    cases h : b.initNeg <;> simp [h] at hSignLo hSignHi
    · exact mul_neg_of_pos_of_neg hSignLo hSignHi
    · exact mul_neg_of_neg_of_pos hSignLo hSignHi
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ))) :=
    continuousOn_hardyZ.mono fun x hx => hloPos.le.trans hx.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hle hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hle hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hprod
  have htIoo : t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)) :=
    ⟨lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
     lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero))⟩
  exact ⟨t, htIoo, (hardyZ_eq_zero_iff_riemannZeta (hloPos.le.trans htIoo.1.le)).mp hzero⟩

end TabSincSound

/-! ### 6. Zero-Sinc Touching-Grid Nudge Eliminator & Top-Window Glue Theorem -/

section TouchNudgeAndGlue

/-- Elementary Lipschitz bound on `centeredMainPoly ν t`:
    `‖centeredMainPoly ν t' - centeredMainPoly ν t‖ ≤ √ν · log ν · |t' - t|` (for `ν ≥ 1`). -/
theorem centeredMainPoly_lip {ν : ℕ} (hν : 1 ≤ ν) (t t' : ℝ) :
    ‖centeredMainPoly ν t' - centeredMainPoly ν t‖ ≤
      Real.sqrt (ν : ℝ) * Real.log (ν : ℝ) * |t' - t| := by
  unfold centeredMainPoly
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hlogNN : 0 ≤ Real.log (ν : ℝ) := Real.log_nonneg (by exact_mod_cast hν)
  have hterm : ∀ n ∈ Finset.Icc 1 ν,
      ‖((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          Complex.exp (I * (((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ) : ℝ) : ℂ)) * (t' : ℂ)) -
        ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          Complex.exp (I * (((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ) : ℝ) : ℂ)) * (t : ℂ))‖ ≤
        (1 / Real.sqrt (n : ℝ)) * (Real.log (ν : ℝ) / 2 * |t' - t|) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have heq : Complex.exp (I * (((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ) : ℝ) : ℂ)) * (t' : ℂ)) -
        Complex.exp (I * (((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ) : ℝ) : ℂ)) * (t : ℂ)) =
        expI ((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * t') -
        expI ((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * t) := by
      unfold expI; congr 2 <;> push_cast <;> ring
    rw [heq]
    refine (expI_sub_norm_le_abs _ _).trans ?_
    rw [show (Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * t' - (Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * t =
        (Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * (t' - t) by ring, abs_mul]
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1)
    have hlognLe : Real.log (n : ℝ) ≤ Real.log (ν : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hn.2)
    have habs : |Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)| ≤ Real.log (ν : ℝ) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ν, (1 / Real.sqrt (n : ℝ)) * (Real.log (ν : ℝ) / 2 * |t' - t|) :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Icc 1 ν, (1 / Real.sqrt (n : ℝ))) * (Real.log (ν : ℝ) / 2 * |t' - t|) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * Real.sqrt (ν : ℝ)) * (Real.log (ν : ℝ) / 2 * |t' - t|) :=
        mul_le_mul_of_nonneg_right (sum_inv_sqrt_le_two_sqrt ν) (by positivity)
    _ = Real.sqrt (ν : ℝ) * Real.log (ν : ℝ) * |t' - t| := by ring

/-- Zero-sinc touching-grid nudge certificate: resolves a touching grid bracket `(mLo, mHi)`
    (nudging `mLo` by `dUlpLo` ULPs of `1/den`, e.g. `1`, and `mHi` by `dUlpHi = 0`) using ONLY
    1 grid sample per endpoint (`< 0.1 ms`!) and ZERO sinc stencils/interpolations! -/
structure TouchNudgeBracket where
  mLo : Nat
  mHi : Nat
  pLo : Nat
  pHi : Nat
  dUlpLo : Nat
  dUlpHi : Nat
  sLo : CN48
  sHi : CN48
  errBound48 : Nat
  initNeg : Bool

/-- Pure-`Nat` single-sample Lipschitz-nudged sign verifier (`ZERO` sinc sum!). -/
def checkTouchNudgeEndpoint (wa : SincWindowAnchor) (m pNum dUlp : Nat)
    (sVal : CN48) (errBound48 : Nat) (wantNeg : Bool) : Bool :=
  (Nat.ble wa.pLoWin pNum && Nat.ble pNum wa.pHiWin) &&
  let lhs := Nat.shiftLeft pNum wa.tShift
  let rhs := Nat.mul (Nat.add wa.t0Num (Nat.mul m wa.hNum)) wa.den
  let absDiff := if Nat.ble rhs lhs then Nat.sub lhs rhs else Nat.sub rhs lhs
  Nat.ble absDiff (Nat.shiftLeft dUlp wa.tShift) &&
  let dp := Nat.sub pNum wa.pLoWin
  let rot := cosSinTurns48 (evalTurns96 wa dp)
  let p96 := evalP96 wa dp
  opt1Bind (Psi094.Quarter.safe p96) fun corrRaw =>
    let tnqN48 := if wa.ν % 2 == 0 then Nat.sub B48 wa.tNegQuarter48 else Nat.add B48 wa.tNegQuarter48
    let corrTerm := n48Mul tnqN48 corrRaw
    let corrAbs48 := n48Abs48 corrTerm
    let corrRawAbs48 := n48Abs48 corrRaw
    let sAbs48 := Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im)
    let rotErr48 := Nat.add wa.phiErr48 137
    (Nat.ble sAbs48 (Nat.mul 1000 Q48) &&
     Nat.ble rotErr48 (Nat.div Q48 20) &&
     Nat.ble corrAbs48 (Nat.mul 10 Q48) &&
     Nat.ble corrRawAbs48 (Nat.mul 100 Q48)) &&
    let epsPoly48 := Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48)
    let tPoly := Nat.mul 2 epsPoly48
    let tRot := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 rotErr48) sAbs48) 48) 2
    let epsCorr48 :=
      Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add corrRawAbs48 (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1
    let totErr := Nat.add (Nat.add (Nat.add (Nat.add tPoly tRot) epsCorr48) wa.errRS0_48) 4
    Nat.ble totErr errBound48 &&
    let re1 := n48Sub (n48Mul rot.re sVal.re) (n48Mul rot.im sVal.im)
    let ms := n48Add re1 re1
    let zVal := n48Add ms corrTerm
    let zNeg := Nat.blt zVal B48
    let zAbs := if zNeg then Nat.sub B48 zVal else Nat.sub zVal B48
    Nat.blt errBound48 zAbs && (zNeg == wantNeg)

def checkTouchNudgeBracket (wa : SincWindowAnchor) (b : TouchNudgeBracket) : Bool :=
  Nat.ble b.pLo b.pHi &&
    checkTouchNudgeEndpoint wa b.mLo b.pLo b.dUlpLo b.sLo b.errBound48 b.initNeg &&
    checkTouchNudgeEndpoint wa b.mHi b.pHi b.dUlpHi b.sHi b.errBound48 (!b.initNeg)

/-- Soundness of `checkTouchNudgeEndpoint`: certifies the strict sign of `Zeta.hardyZ (pNum / wa.den)`
    from a single grid sample `sVal` at `t_m` + `centeredMainPoly_lip` (ZERO sinc sum!). -/
theorem checkTouchNudgeEndpoint_sound {wa : SincWindowAnchor}
    {m pNum dUlp errBound48 : Nat} {sVal : CN48} {wantNeg : Bool}
    (hwa : wa.Valid)
    (hGrid : ‖cn48Val sVal -
      centeredMainPoly wa.ν (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
        (m : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
      (wa.epsGrid48 : ℝ) / Q48R)
    (hok : checkTouchNudgeEndpoint wa m pNum dUlp sVal errBound48 wantNeg = true) :
    if wantNeg then Zeta.hardyZ ((pNum : ℝ) / (wa.den : ℝ)) < 0
    else 0 < Zeta.hardyZ ((pNum : ℝ) / (wa.den : ℝ)) := by
  unfold checkTouchNudgeEndpoint at hok
  obtain ⟨hRng, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true] at hRng
  have hpLo : wa.pLoWin ≤ pNum := Nat.le_of_ble_eq_true hRng.1
  have hpHi : pNum ≤ wa.pHiWin := Nat.le_of_ble_eq_true hRng.2
  set lhs := Nat.shiftLeft pNum wa.tShift
  set rhs := Nat.mul (Nat.add wa.t0Num (Nat.mul m wa.hNum)) wa.den
  obtain ⟨hDiffB, hok⟩ := (Bool.and_eq_true _ _).mp hok
  have hDiffN : (if Nat.ble rhs lhs then Nat.sub lhs rhs else Nat.sub rhs lhs) ≤ Nat.shiftLeft dUlp wa.tShift :=
    Nat.le_of_ble_eq_true hDiffB
  set dp := Nat.sub pNum wa.pLoWin
  set rot := cosSinTurns48 (evalTurns96 wa dp)
  set p96 := evalP96 wa dp
  obtain ⟨corrRaw, hcorr, hok⟩ := opt1Bind_true hok
  set tnqN48 := if wa.ν % 2 == 0 then Nat.sub B48 wa.tNegQuarter48 else Nat.add B48 wa.tNegQuarter48
  obtain ⟨hG, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true] at hG
  obtain ⟨⟨⟨hsB, hRotB⟩, hCorrB⟩, hCorrRawB⟩ := hG
  obtain ⟨hBudB, hok⟩ := (Bool.and_eq_true _ _).mp hok
  have hBudN : Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul 2 (Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48)))
      (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
        (Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im))) 48) 2))
      (Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1)) wa.errRS0_48) 4 ≤ errBound48 := Nat.le_of_ble_eq_true hBudB
  set tR : ℝ := (pNum : ℝ) / (wa.den : ℝ)
  set tmR : ℝ := (wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ) + (m : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ))
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have h2sPos : (0 : ℝ) < ((2 ^ wa.tShift : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have htDiff : |tR - tmR| ≤ (dUlp : ℝ) / (wa.den : ℝ) := by
    have hsp : tR - tmR = ((lhs : ℝ) - (rhs : ℝ)) / ((wa.den : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ)) := by
      dsimp only [tR, tmR, lhs, rhs]; rw [nat_shiftLeft_mul, nat_mul_eq, nat_add_eq, nat_mul_eq]
      push_cast; field_simp [hdenR.ne', h2sPos.ne']
    have habs : |(lhs : ℝ) - (rhs : ℝ)| ≤ ((dUlp : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ)) := by
      by_cases h : rhs ≤ lhs
      · rw [Nat.ble_eq.mpr h, ite_eq_left_iff.mpr (by intro h'; exact absurd rfl h'), nat_sub_eq] at hDiffN
        rw [abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr h)))]
        have : ((lhs - rhs : Nat) : ℝ) ≤ ((Nat.shiftLeft dUlp wa.tShift : Nat) : ℝ) := Nat.cast_le.mpr hDiffN
        rw [Nat.cast_sub h, nat_shiftLeft_mul, Nat.cast_mul] at this; exact this
      · have hlt : lhs < rhs := Nat.lt_of_not_le h
        rw [Bool.eq_false_iff.mpr (fun hc => h (Nat.le_of_ble_eq_true hc)),
          ite_eq_right_iff.mpr (by intro h'; cases h'), nat_sub_eq] at hDiffN
        rw [abs_of_neg (by linarith [show (lhs : ℝ) < (rhs : ℝ) by exact_mod_cast hlt])]
        have : ((rhs - lhs : Nat) : ℝ) ≤ ((Nat.shiftLeft dUlp wa.tShift : Nat) : ℝ) := Nat.cast_le.mpr hDiffN
        rw [Nat.cast_sub hlt.le, nat_shiftLeft_mul, Nat.cast_mul] at this; linarith
    rw [hsp, abs_div, abs_of_pos (mul_pos hdenR h2sPos)]
    calc |(lhs : ℝ) - (rhs : ℝ)| / ((wa.den : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ))
        ≤ ((dUlp : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ)) / ((wa.den : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ)) :=
          div_le_div_of_nonneg_right habs (mul_pos hdenR h2sPos).le
      _ = (dUlp : ℝ) / (wa.den : ℝ) := mul_div_mul_right _ _ h2sPos.ne'
  have hPolyErr : ‖cn48Val sVal - centeredMainPoly wa.ν tR‖ ≤
      ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by
    have hlip := centeredMainPoly_lip hwa.hν1 tmR tR
    have hlip2 : Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) * |tR - tmR| ≤
        (dUlp : ℝ) * ((wa.lipSlope48 : ℝ) / Q48R) := by
      have h1 := mul_le_mul_of_nonneg_left htDiff
        (mul_nonneg (Real.sqrt_nonneg (wa.ν : ℝ)) (Real.log_nonneg (Nat.one_le_cast.mpr hwa.hν1)))
      have h2 : Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) * ((dUlp : ℝ) / (wa.den : ℝ)) =
          (dUlp : ℝ) * (Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) / (wa.den : ℝ)) := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hwa.hLip (Nat.cast_nonneg _))
    have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val sVal) (centeredMainPoly wa.ν tmR) (centeredMainPoly wa.ν tR)
    rw [norm_sub_rev (centeredMainPoly wa.ν tmR)] at htri
    rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
    linarith
  -- Identical 4-step Q48 arithmetic + Riemann-Siegel error triangle inequality as `checkSincEndpoint48_val_error`!
  have htLoLe : (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ tR := div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLo) hdenR.le
  have htHiLe : tR ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hpHi) hdenR.le
  have hsBd : ‖cn48Val sVal‖ ≤ 1000 := by
    have hle := Nat.le_of_ble_eq_true hsB
    have hleR : ((Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im) : Nat) : ℝ) / Q48R ≤ 1000 := by
      rw [div_le_iff₀ Q48R_pos]
      have : ((Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im) : Nat) : ℝ) ≤ (Nat.mul 1000 Q48 : Nat) := Nat.cast_le.mpr hle
      simpa [nat_mul_eq, Q48R] using this
    exact (cn48_norm_le_abs48 _).trans hleR
  have hRotAcc := hwa.hRot pNum hpLo hpHi
  have hRotNorm : ‖cn48Val rot‖ ≤ 1.05 := by
    have hle := Nat.le_of_ble_eq_true hRotB
    have h20 : (wa.phiErr48 + 137) * 20 ≤ Q48 :=
      le_trans (Nat.mul_le_mul_right 20 hle) (Nat.div_mul_le_self Q48 20)
    have hleR : ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R ≤ 1 / 20 := by
      have h20R : ((wa.phiErr48 + 137 : Nat) : ℝ) * 20 ≤ Q48R := by
        have := Nat.cast_le (α := ℝ).mpr h20
        rwa [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [div_le_iff₀ Q48R_pos, show (1 / 20 : ℝ) * Q48R = Q48R / 20 by ring,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
      exact h20R
    have htri := norm_add_le (expI (sincTargetPhase wa.ν tR)) (cn48Val rot - expI (sincTargetPhase wa.ν tR))
    rw [add_sub_cancel, norm_expI] at htri
    have h105 : (1 : ℝ) + 1 / 20 = 1.05 := by norm_num
    linarith only [htri, hRotAcc, hleR, h105]
  have hCorrNorm : |n48Val (n48Mul tnqN48 corrRaw)| ≤ 10 := by
    rw [n48Abs48_val, div_le_iff₀ Q48R_pos]
    have : (n48Abs48 (n48Mul tnqN48 corrRaw) : ℝ) ≤ (Nat.mul 10 Q48 : Nat) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true hCorrB)
    simpa [nat_mul_eq, Q48R] using this
  have hcorrRawBd : |n48Val corrRaw| ≤ 100 := by
    rw [n48Abs48_val, div_le_iff₀ Q48R_pos]
    have : (n48Abs48 corrRaw : ℝ) ≤ (Nat.mul 100 Q48 : Nat) := Nat.cast_le.mpr (Nat.le_of_ble_eq_true hCorrRawB)
    simpa [nat_mul_eq, Q48R] using this
  have htnqVal : n48Val tnqN48 = -((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R) :=
    n48Val_signedTnq hwa.hTnqLe
  have htnqLe1 : |n48Val tnqN48| ≤ 1 := by
    rw [htnqVal, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le), div_le_one Q48R_pos]
    exact_mod_cast hwa.hTnqLe
  have hpRng : 0 ≤ Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) ∧ Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) ≤ 1 := by
    rw [← hwa.hFloor tR htLoLe htHiLe]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _)), by linarith [Nat.lt_floor_add_one (Real.sqrt (tR / (2 * Real.pi)))]⟩
  have hcorrRawSpec := Psi094.Quarter.safe_spec hpRng.1 hpRng.2 (hwa.hP96 pNum hpLo hpHi) hcorr
  have hmulCorr : |n48Val (n48Mul tnqN48 corrRaw) -
      (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw| ≤ 1 / Q48R := by
    have hm := n48Mul_approx (n48Mul_noUnder_of_abs (x := tnqN48) (y := corrRaw)
      (by nlinarith only [htnqLe1, hcorrRawBd, abs_nonneg (n48Val tnqN48), abs_nonneg (n48Val corrRaw)]))
    rwa [htnqVal] at hm
  set corrTerm := n48Mul tnqN48 corrRaw
  have hcorrErr : |n48Val corrTerm - rsCorrTerm wa.ν tR| ≤
      ((Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1 : Nat) : ℝ) / Q48R := by
    set pR : ℝ := Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ)
    have hrsEq : rsCorrTerm wa.ν tR = (-((-1 : ℝ) ^ wa.ν)) * (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * correction pR := by
      unfold rsCorrTerm; dsimp only [pR]; ring
    rw [hrsEq]
    have hsp : n48Val corrTerm - (-((-1 : ℝ) ^ wa.ν)) * (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * correction pR =
        (n48Val corrTerm - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw) +
        (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)) +
        (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) * correction pR) := by ring
    rw [hsp]
    have htri := (abs_add_le
      ((n48Val corrTerm - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw) +
       (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)))
      ((-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) * correction pR))).trans
      (add_le_add (abs_add_le
        (n48Val corrTerm - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw)
        ((-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)))) le_rfl)
    have hsgn : |-((-1 : ℝ) ^ wa.ν)| = 1 := by rw [abs_neg, abs_pow, abs_neg, abs_one, one_pow]
    simp only [abs_mul, hsgn, one_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)] at htri
    have hcpAbs : |correction pR| ≤ ((Nat.add (n48Abs48 corrRaw) (1 <<< 28) : Nat) : ℝ) / Q48R := by
      have h1 := abs_sub_abs_le_abs_sub (correction pR) (n48Val corrRaw)
      rw [abs_sub_comm] at hcorrRawSpec; rw [n48Abs48_val] at h1
      have h2 : ((Nat.add (n48Abs48 corrRaw) (1 <<< 28) : Nat) : ℝ) / Q48R =
          (n48Abs48 corrRaw : ℝ) / Q48R + ((2 ^ 28 : Nat) : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]; norm_num
      linarith
    have hm1 : ((wa.tNegQuarter48 : ℝ) / Q48R) * |n48Val corrRaw - correction pR| ≤
        ((Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2 : Nat) : ℝ) / Q48R := by
      have ha := mul_le_mul_of_nonneg_left hcorrRawSpec (div_nonneg (Nat.cast_nonneg wa.tNegQuarter48) Q48R_pos.le)
      have hb : ((wa.tNegQuarter48 : ℝ) / Q48R) * (((2 ^ 28 : Nat) : ℝ) / Q48R) ≤
          ((Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2 : Nat) : ℝ) / Q48R := by
        convert q48_mul_shift_le wa.tNegQuarter48 (1 <<< 28) using 3
      exact ha.trans hb
    have hm2 : |(wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))| * |correction pR| ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2 : Nat) : ℝ) / Q48R := by
      have ha := mul_le_mul (hwa.hTnq tR htLoLe htHiLe) hcpAbs (abs_nonneg _)
        (div_nonneg (Nat.cast_nonneg wa.tNegQuarterErr48) Q48R_pos.le)
      rw [mul_comm ((wa.tNegQuarterErr48 : ℝ) / Q48R)] at ha
      exact ha.trans (q48_mul_shift_le (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48)
    set e1 := Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2
    set e2 := Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2
    have hesp : ((Nat.add (Nat.add e1 e2) 1 : Nat) : ℝ) / Q48R = (e1 : ℝ) / Q48R + (e2 : ℝ) / Q48R + 1 / Q48R := by
      simp only [nat_add_eq, Nat.cast_add, Nat.cast_one, add_div]
    linarith only [htri, hmulCorr, hm1, hm2, hesp]
  -- Q48 arithmetic for `zVal = 2 * re1 + corrTerm`
  set m1 := n48Mul rot.re sVal.re
  set m2 := n48Mul rot.im sVal.im
  set re1 := n48Sub m1 m2
  set ms := n48Add re1 re1
  set zVal := n48Add ms corrTerm
  have hrr := Complex.abs_re_le_norm (cn48Val rot); rw [cn48Val_re] at hrr
  have hri := Complex.abs_im_le_norm (cn48Val rot); rw [cn48Val_im] at hri
  have hsr := Complex.abs_re_le_norm (cn48Val sVal); rw [cn48Val_re] at hsr
  have hsi := Complex.abs_im_le_norm (cn48Val sVal); rw [cn48Val_im] at hsi
  have hm1 := n48Mul_approx (n48Mul_noUnder_of_abs (x := rot.re) (y := sVal.re)
    (by nlinarith only [hrr, hRotNorm, hsr, hsBd, abs_nonneg (n48Val rot.re), abs_nonneg (n48Val sVal.re)]))
  have hm2 := n48Mul_approx (n48Mul_noUnder_of_abs (x := rot.im) (y := sVal.im)
    (by nlinarith only [hri, hRotNorm, hsi, hsBd, abs_nonneg (n48Val rot.im), abs_nonneg (n48Val sVal.im)]))
  have h1Q : 1 / Q48R ≤ 1 := by rw [div_le_one Q48R_pos]; unfold Q48R Q48; norm_num
  have hm1A : |n48Val m1| ≤ 1051 := by
    have htri := abs_sub_abs_le_abs_sub (n48Val m1) (n48Val rot.re * n48Val sVal.re); rw [abs_mul] at htri
    have hmul := mul_le_mul (hrr.trans hRotNorm) (hsr.trans hsBd) (abs_nonneg _) (by norm_num)
    linarith only [htri, hm1, h1Q, hmul]
  have hm2A : |n48Val m2| ≤ 1051 := by
    have htri := abs_sub_abs_le_abs_sub (n48Val m2) (n48Val rot.im * n48Val sVal.im); rw [abs_mul] at htri
    have hmul := mul_le_mul (hri.trans hRotNorm) (hsi.trans hsBd) (abs_nonneg _) (by norm_num)
    linarith only [htri, hm2, h1Q, hmul]
  have hre1V : n48Val re1 = n48Val m1 - n48Val m2 := by
    apply n48Sub_val
    unfold n48Val B48R at hm1A hm2A
    have h1 := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hm1A).1
    have h2 := (div_le_iff₀ Q48R_pos).mp (abs_le.mp hm2A).2
    have hBQ : (B48 : ℝ) = 4096 * Q48R := by unfold B48 Q48R Q48; norm_num
    exact_mod_cast (show (m2 : ℝ) ≤ (m1 : ℝ) + (B48 : ℝ) by nlinarith only [h1, h2, hBQ, Q48R_pos])
  have hre1Err : |n48Val re1 - (cn48Val rot * cn48Val sVal).re| ≤ 2 / Q48R := by
    rw [hre1V, Complex.mul_re, cn48Val_re, cn48Val_im, cn48Val_re, cn48Val_im]
    have hsp : n48Val m1 - n48Val m2 - (n48Val rot.re * n48Val sVal.re - n48Val rot.im * n48Val sVal.im) =
        (n48Val m1 - n48Val rot.re * n48Val sVal.re) - (n48Val m2 - n48Val rot.im * n48Val sVal.im) := by ring
    rw [hsp]; linarith [abs_sub (n48Val m1 - n48Val rot.re * n48Val sVal.re) (n48Val m2 - n48Val rot.im * n48Val sVal.im)]
  have hre1A : |n48Val re1| ≤ 1052 := by
    have h1 := abs_sub_abs_le_abs_sub (n48Val re1) (cn48Val rot * cn48Val sVal).re
    have h2 : |(cn48Val rot * cn48Val sVal).re| ≤ 1050 := by
      calc _ ≤ ‖cn48Val rot * cn48Val sVal‖ := Complex.abs_re_le_norm _
        _ = ‖cn48Val rot‖ * ‖cn48Val sVal‖ := norm_mul _ _
        _ ≤ 1.05 * 1000 := mul_le_mul hRotNorm hsBd (norm_nonneg _) (by norm_num)
        _ = 1050 := by norm_num
    linarith
  have hmsV : n48Val ms = n48Val re1 + n48Val re1 := n48Add_val_of_le hre1A hre1A (by norm_num)
  have hmsA : |n48Val ms| ≤ 2104 := by rw [hmsV]; exact (abs_add_le _ _).trans (by linarith)
  have hzV : n48Val zVal = n48Val ms + n48Val corrTerm := n48Add_val_of_le hmsA hCorrNorm (by norm_num)
  have hArith : |n48Val zVal - (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm)| ≤ 4 / Q48R := by
    rw [hzV, hmsV, show n48Val re1 + n48Val re1 + n48Val corrTerm - (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm) =
      2 * (n48Val re1 - (cn48Val rot * cn48Val sVal).re) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Combine with `hardyZApproximantRS₀_eq_centered` + `abs_hardyZRemainderRS₀_le`:
  have hZDiff : |Zeta.hardyZ tR - (2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR)| ≤
      hardyZErrorBoundRS₀ tR := by
    rw [← hardyZApproximantRS₀_eq_centered (hwa.hFloor tR htLoLe htHiLe)]
    exact abs_hardyZRemainderRS₀_le (hwa.hT16 tR htLoLe htHiLe)
  have hCross : |2 * (cn48Val rot * cn48Val sVal).re - 2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re| ≤
      2 * ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ +
      2 * ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Complex.sub_re]
    have hNorm : ‖cn48Val rot * cn48Val sVal - expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR‖ ≤
        ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ +
        ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by
      have hsp : cn48Val rot * cn48Val sVal - expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR =
          (cn48Val rot - expI (sincTargetPhase wa.ν tR)) * cn48Val sVal +
          expI (sincTargetPhase wa.ν tR) * (cn48Val sVal - centeredMainPoly wa.ν tR) := by ring
      rw [hsp]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_expI, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hRotAcc (norm_nonneg _)) hPolyErr
    have hmul := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hNorm) zero_le_two
    have halg : 2 * (((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ +
        ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R) =
        2 * ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ +
        2 * ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by ring
    linarith only [hmul, halg]
  have hRotTerm : 2 * ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ ≤
      ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
        (Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im))) 48) 2 : Nat) : ℝ) / Q48R := by
    have h1 : 2 * ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ =
        2 * (((Nat.add wa.phiErr48 137 : Nat) : ℝ) / Q48R) * ‖cn48Val sVal‖ := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left (cn48_norm_le_abs48 sVal)
      (show (0 : ℝ) ≤ 2 * (((Nat.add wa.phiErr48 137 : Nat) : ℝ) / Q48R) by positivity)).trans
      (q48_two_mul_shift_le (Nat.add wa.phiErr48 137) (Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im)))
  have hTotalErr : |Zeta.hardyZ tR - n48Val zVal| ≤ (errBound48 : ℝ) / Q48R := by
    set tPolyN := Nat.mul 2 (Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48))
    set tRotN := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
      (Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im))) 48) 2
    set epsCorrN := Nat.add (Nat.add
      (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
      (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2)) 1
    have hBudR : ((Nat.add (Nat.add (Nat.add (Nat.add tPolyN tRotN) epsCorrN) wa.errRS0_48) 4 : Nat) : ℝ) / Q48R ≤
        (errBound48 : ℝ) / Q48R :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hBudN) Q48R_pos.le
    have hBudSp : ((Nat.add (Nat.add (Nat.add (Nat.add tPolyN tRotN) epsCorrN) wa.errRS0_48) 4 : Nat) : ℝ) / Q48R =
        (tPolyN : ℝ) / Q48R + (tRotN : ℝ) / Q48R + (epsCorrN : ℝ) / Q48R + (wa.errRS0_48 : ℝ) / Q48R + 4 / Q48R := by
      simp only [nat_add_eq, Nat.cast_add, Nat.cast_ofNat, add_div]
    have htPolyEq : (tPolyN : ℝ) / Q48R =
        2 * ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by
      dsimp only [tPolyN]; rw [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]
    have h1 := abs_sub_le (Zeta.hardyZ tR) (2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR) (n48Val zVal)
    have h2 := abs_sub_le (2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR)
      (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm) (n48Val zVal)
    have h3 : |(2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR) -
        (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm)| ≤
        |2 * (cn48Val rot * cn48Val sVal).re - 2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re| +
        |n48Val corrTerm - rsCorrTerm wa.ν tR| := by
      have hsp : (2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR) -
          (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm) =
          -(2 * (cn48Val rot * cn48Val sVal).re - 2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re) -
          (n48Val corrTerm - rsCorrTerm wa.ν tR) := by ring
      rw [hsp]; exact (abs_sub _ _).trans (by rw [abs_neg])
    rw [abs_sub_comm (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm)] at h2
    have h5 := hwa.hErrRS0 tR htLoLe htHiLe
    linarith only [h1, h2, h3, h5, hZDiff, hArith, hCross, hRotTerm, hcorrErr, hBudR, hBudSp, htPolyEq]
  -- Sign extraction from `Nat.blt errBound48 zAbs && (zNeg == wantNeg) = true`
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hltR : (errBound48 : ℝ) / Q48R <
      ((if Nat.blt zVal B48 then Nat.sub B48 zVal else Nat.sub zVal B48 : Nat) : ℝ) / Q48R :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.blt_eq.mp hok.1)) Q48R_pos
  cases hw : wantNeg
  · simp only [Bool.false_eq_true, ite_false]
    have hnegF : Nat.blt zVal B48 = false := hok.2.trans hw
    have hge : B48 ≤ zVal := Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at hnegF; cases hnegF
    simp only [hnegF, Bool.false_eq_true, ite_false] at hltR
    have hval : ((Nat.sub zVal B48 : Nat) : ℝ) / Q48R = n48Val zVal := by
      unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hge]
    rw [hval] at hltR; linarith [(abs_le.mp hTotalErr).1]
  · simp only [ite_true]
    have hnegT : Nat.blt zVal B48 = true := hok.2.trans hw
    have hltB : zVal < B48 := Nat.blt_eq.mp hnegT
    simp only [hnegT, ite_true] at hltR
    have hval : ((Nat.sub B48 zVal : Nat) : ℝ) / Q48R = -n48Val zVal := by
      unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hltB.le]; ring
    rw [hval] at hltR; linarith [(abs_le.mp hTotalErr).2]

/-- **Soundness of `checkTouchNudgeBracket`**: resolves a touching grid pair `(mLo, mHi)`
    with ZERO sinc evaluations, certifying a genuine critical-line zero inside `(pLo/den, pHi/den)`! -/
theorem checkTouchNudgeBracket_zero {wa : SincWindowAnchor} {b : TouchNudgeBracket}
    (hwa : wa.Valid)
    (hGridLo : ‖cn48Val b.sLo - centeredMainPoly wa.ν
      (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) + (b.mLo : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
      (wa.epsGrid48 : ℝ) / Q48R)
    (hGridHi : ‖cn48Val b.sHi - centeredMainPoly wa.ν
      (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) + (b.mHi : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
      (wa.epsGrid48 : ℝ) / Q48R)
    (hok : checkTouchNudgeBracket wa b = true) :
    ∃ t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  unfold checkTouchNudgeBracket at hok; simp only [Bool.and_eq_true] at hok
  have hleN : b.pLo ≤ b.pHi := Nat.le_of_ble_eq_true hok.1.1
  have hSignLo := checkTouchNudgeEndpoint_sound hwa hGridLo hok.1.2
  have hSignHi := checkTouchNudgeEndpoint_sound hwa hGridHi hok.2
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have hle : (b.pLo : ℝ) / (wa.den : ℝ) ≤ (b.pHi : ℝ) / (wa.den : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hleN) hdenR.le
  have hpLoWin : wa.pLoWin ≤ b.pLo := by
    have h1 := hok.1.2
    unfold checkTouchNudgeEndpoint at h1
    obtain ⟨hRng, _⟩ := (Bool.and_eq_true _ _).mp h1
    simp only [Bool.and_eq_true] at hRng
    exact Nat.le_of_ble_eq_true hRng.1
  have hloPos : 0 < (b.pLo : ℝ) / (wa.den : ℝ) := by
    have h16 := hwa.hT16 ((wa.pLoWin : ℝ) / (wa.den : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwa.hWinOrd) hdenR.le)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hposW : 0 < (wa.pLoWin : ℝ) / (wa.den : ℝ) := by linarith [(le_div_iff₀ h2pi).mp h16]
    exact lt_of_lt_of_le hposW (div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLoWin) hdenR.le)
  have hprod : Zeta.hardyZ ((b.pLo : ℝ) / (wa.den : ℝ)) * Zeta.hardyZ ((b.pHi : ℝ) / (wa.den : ℝ)) < 0 := by
    cases h : b.initNeg <;> simp [h] at hSignLo hSignHi
    · exact mul_neg_of_pos_of_neg hSignLo hSignHi
    · exact mul_neg_of_neg_of_pos hSignLo hSignHi
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ))) :=
    continuousOn_hardyZ.mono fun x hx => hloPos.le.trans hx.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hle hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hle hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hprod
  have htIoo : t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)) :=
    ⟨lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
     lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero))⟩
  exact ⟨t, htIoo, (hardyZ_eq_zero_iff_riemannZeta (hloPos.le.trans htIoo.1.le)).mp hzero⟩

end TouchNudgeAndGlue


#print axioms checkSincTabQ48Bracket_zero
#print axioms checkTouchNudgeBracket_zero
end Psi094.Direct
