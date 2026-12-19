import Psi094.RS.Tight
import Psi094.Direct.Bracket

/-! The enclosure of the main sum is unchanged. The final comparison is
performed with the smaller certified analytic remainder. -/
namespace Psi094.RS.TightDot
open Psi094.RS.Dot
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge
open Real
set_option autoImplicit false
set_option maxHeartbeats 1900000

def check (ν m ef ez : ℕ) (r z : CN48) (neg : Bool) :=
  Horner.Tight.safe ν m (realNum r z) (cost ef ez z) neg

variable {ν m ef ez : ℕ} {z r : CN48} {t : ℝ} {neg : Bool}
theorem sign (ht : 16 ≤ t/(2*π)) (hf : ⌊Real.sqrt (t/(2*π))⌋₊ = ν)
    (hm : |(m:ℝ)/Q96R - (Real.sqrt (t/(2*π))-ν)| ≤ 1/Q48R)
    (hr : ‖cn48Val r - expI (sincTargetPhase ν t)‖ ≤ (ef:ℝ)/Q48R)
    (hz : ‖cn48Val z - centeredMainPoly ν t‖ ≤ (ez:ℝ)/Q48R)
    (hc : check ν m ef ez r z neg = true) :
    if neg then Zeta.hardyZ t < 0 else 0 < Zeta.hardyZ t := by
  apply Horner.Tight.sign ht hf _ (project hr hz) hc
  exact hm.trans (by norm_num [Q48R,Q48])

#print axioms sign
end Psi094.RS.TightDot


namespace Psi094.RS.TightWindow
open Real Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.StageTwo.Opt.OSV5P3
open Psi094.Direct
open Psi094.Direct.Poly (pointOK Grid valueAt pointOK_sound)
set_option autoImplicit false
set_option maxHeartbeats 1600000

def endpoint (wa : SincWindowAnchor) (x m : ℕ) (s : List CN48) (neg : Bool) : Bool :=
  let z := valueAt (Nat.sub x (Direct.Poly.base wa m)) s
  Nat.ble wa.pLoWin x && Nat.ble x wa.pHiWin && Nat.beq wa.den (2^wa.tShift) &&
  pointOK wa x m s z &&
  TightDot.check wa.ν (evalP96 wa (Nat.sub x wa.pLoWin)) (wa.phiErr48 + 137)
    (Interp.allowance wa.epsGrid48) (cosSinTurns48 (evalTurns96 wa (Nat.sub x wa.pLoWin))) z neg

theorem endpoint_sound {wa : SincWindowAnchor} {x m : ℕ} {s : List CN48} {neg : Bool}
    (hwa : wa.Valid) (hs : Grid wa m s) (hok : endpoint wa x m s neg = true) :
    if neg then Zeta.hardyZ ((x:ℝ) / (wa.den:ℝ)) < 0
    else 0 < Zeta.hardyZ ((x:ℝ) / (wa.den:ℝ)) := by
  simp only [endpoint,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hl,hu⟩,hd⟩,hp⟩,hc⟩ := hok
  have h1 := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hl)
    (Nat.cast_nonneg (α:=ℝ) wa.den)
  have h2 := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hu)
    (Nat.cast_nonneg (α:=ℝ) wa.den)
  have hz := pointOK_sound hwa hs hp
  rw [← hd] at hz
  exact TightDot.sign (hwa.hT16 _ h1 h2) (hwa.hFloor _ h1 h2) (hwa.hP96 x hl hu)
    (hwa.hRot x hl hu) hz hc

def pair (wa : SincWindowAnchor) (b : SincTabBracket) (x y : ℕ) : Bool :=
  Nat.ble x y && Nat.ble wa.pLoWin x &&
  endpoint wa x b.mStartLo b.sGridLo b.initNeg &&
  endpoint wa y b.mStartHi b.sGridHi (!b.initNeg)

theorem pair_zero {u v : ℕ} {wa : SincWindowAnchor} {b : SincTabBracket}
    (hwa : wa.Valid) (hGridLo : Grid wa b.mStartLo b.sGridLo)
    (hGridHi : Grid wa b.mStartHi b.sGridHi)
    (hok : pair wa b u v = true) :
    ∃ t ∈ Set.Ioo ((u : ℝ) / (wa.den : ℝ)) ((v : ℝ) / (wa.den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  simp only [pair,Bool.and_eq_true,Nat.ble_eq] at hok
  obtain ⟨⟨⟨hleN,hpLoWin⟩,hl⟩,hr⟩ := hok
  have hSignLo := endpoint_sound hwa hGridLo hl
  have hSignHi := endpoint_sound hwa hGridHi hr
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have hle : (u : ℝ) / (wa.den : ℝ) ≤ (v : ℝ) / (wa.den : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hleN) hdenR.le
  have hloPos : 0 < (u : ℝ) / (wa.den : ℝ) := by
    have h16 := hwa.hT16 ((wa.pLoWin : ℝ) / (wa.den : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwa.hWinOrd) hdenR.le)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hposW : 0 < (wa.pLoWin : ℝ) / (wa.den : ℝ) := by linarith [(le_div_iff₀ h2pi).mp h16]
    exact lt_of_lt_of_le hposW (div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLoWin) hdenR.le)
  have hprod : Zeta.hardyZ ((u : ℝ) / (wa.den : ℝ)) * Zeta.hardyZ ((v : ℝ) / (wa.den : ℝ)) < 0 := by
    cases h : b.initNeg <;> simp [h] at hSignLo hSignHi
    · exact mul_neg_of_pos_of_neg hSignLo hSignHi
    · exact mul_neg_of_neg_of_pos hSignLo hSignHi
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc ((u : ℝ) / (wa.den : ℝ)) ((v : ℝ) / (wa.den : ℝ))) :=
    continuousOn_hardyZ.mono fun x hx => hloPos.le.trans hx.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc ((u : ℝ) / (wa.den : ℝ)) ((v : ℝ) / (wa.den : ℝ)),
      Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hle hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hle hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hprod
  have htIoo : t ∈ Set.Ioo ((u : ℝ) / (wa.den : ℝ)) ((v : ℝ) / (wa.den : ℝ)) :=
    ⟨lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
     lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero))⟩
  exact ⟨t, htIoo, (hardyZ_eq_zero_iff_riemannZeta (hloPos.le.trans htIoo.1.le)).mp hzero⟩

#print axioms endpoint_sound
#print axioms pair_zero
end Psi094.RS.TightWindow
