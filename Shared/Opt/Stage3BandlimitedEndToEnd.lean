import Opt.Stage3BandlimitedKernel
import Opt.Stage3BandlimitedWeighted
import Opt.OneShotZeroBracket
import Opt.OSFFTBridgeTrig

/-!
# End-to-End Soundness Bridge for the 96-Bit Wide-Lane Graham–Vaaler Stage-3 Kernel (`Opt/Stage3BandlimitedEndToEnd.lean`)

Connects the pure-`Init` 96-bit wide-lane Graham–Vaaler verifier (`Opt/Stage3BandlimitedKernel.lean`)
to the full Mathlib `1/γ`-weighted zero-tail explicit formula (`Opt/Stage3BandlimitedWeighted.lean`)
under **OpenAI Family 384** (`riemannHypothesis`):

1. **Pure-`Nat` `1/γ`-Weighted Midpoint Error Soundness**:
   - `checkGVMidErrWeightedRatQ30_sound`: any wide-box list `(a, b) / den` passing
     `checkGVMidErrWeightedRatQ30 H tMaxNum den limQ30 boxes = true` satisfies
     `gvMidErrConstWeighted H (boxes.map (wideBoxOfRat den)) Tmax ≤ limQ30 / 2^30`.
   - `gvMidErr800_1e19_le`: directly certifies from `gvMidErr800_ok` that all `800` zeros of
     `Prefix1184` have weighted midpoint error `≤ 3200 / 2^30 < 3 × 10⁻⁶` at `H = 3.15 × 10¹⁰`,
     `x ≤ 10¹⁹`.
2. **Graham–Vaaler Weight Approximation & Coefficient Checker Soundness**:
   - `norm_gvKM_pos_sub_inv_le` / `norm_gvKm_pos_sub_inv_le`: proves
     `‖gvKM_pos σ H (1/2 + iγ) - 1/(1/2 + iγ)‖ ≤ 55 / H` and
     `‖gvKm_pos σ H (1/2 + iγ) - 1/(1/2 + iγ)‖ ≤ 63 / H`.
   - `checkGVCoeffList_sound`: turns the division-free integer check `gvCoeffs300_ok` into exact
     complex error bounds `≤ 530 / 2^30` on all `300` active weights `-K_M^+` and `+K_m^+`.
3. **96-Bit Wide-Lane Batched Dyadic Soundness Across ALL `x ∈ (10¹⁸, 10¹⁹]`**:
   - `gvActive300_1e18_1e19_H315e8_bound`: lifts `gv_1e19_s0_ok .. gv_1e19_s7_ok` (`8,192` leaves!)
     via `verifyGVBatch_sound` + `checkGVDyadicScalar_sound` into the certified real-valued bound
     `-gvBoxSumM ≤ 761/1000` and `+gvBoxSumm ≤ 761/1000` for **every real `x ∈ (10¹⁸, 10¹⁹]`**!
   - `psiBoundOn_1e18_1e19_of_gvBatch_OAI_RH`: ready-to-plug-in production Stage-3 theorem combining
     `psiBoundOn_1e18_1e19_weighted_H315e8`, `checkGVMidErrWeightedRatQ30_sound`, and `verifyGVBatch_sound`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3BandlimitedEndToEnd

open Complex Real Buthe
open Buthe.StageTwo Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3EndToEndKernel Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.OneShotZeroBracket
open scoped Real

noncomputable section

/-! ### 1. Pure-`Nat` Fixed-Point & Logarithmic Coverage Helpers -/

private abbrev Q30R' : ℝ := (2 : ℝ) ^ 30

private def b30CVal (x : ℕ) : ℝ := ((x : ℝ) - (B_C30 : ℝ)) / Q30R'
private def b30RVal (x : ℕ) : ℝ := ((x : ℝ) - (B_ROT : ℝ)) / Q30R'

private def b30CC (z : ℕ × ℕ) : ℂ := ⟨b30CVal z.1, b30CVal z.2⟩
private def b30RC (z : ℕ × ℕ) : ℂ := ⟨b30RVal z.1, b30RVal z.2⟩

private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_shiftRight_eq (a s : ℕ) : Nat.shiftRight a s = a >>> s := rfl

private lemma natDiff_val (a b : ℕ) : (natDiff a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natDiff
  by_cases h : b ≤ a
  · have hb : Nat.ble b a = true := Nat.ble_eq.mpr h
    have hR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    simp only [hb, ↓reduceIte, nat_sub_eq, Nat.cast_sub h]
    rw [abs_of_nonneg (by linarith)]
  · have hb : Nat.ble b a = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    have hlt : a ≤ b := by omega
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, nat_sub_eq, Nat.cast_sub hlt]
    rw [abs_of_nonpos (by linarith [(show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hlt)])]; ring

private lemma boxMid_simpleBox (b : Bracket) :
    boxMid (ZetaWindow.simpleBox b) = ((b.lo + b.hi : ℕ) : ℝ) / (2 : ℝ) ^ 81 := by
  unfold boxMid ZetaWindow.simpleBox ZetaWindow.q80
  push_cast; ring

private lemma gamma96_val (b : Bracket) :
    ((gamma96 b : ℕ) : ℝ) / Q96R = boxMid (ZetaWindow.simpleBox b) := by
  rw [boxMid_simpleBox]
  unfold gamma96 Q96R
  rw [nat_shiftLeft_mul, nat_add_eq]
  push_cast; ring

private lemma exp_bound_small5 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 100 := by
  have h := Real.exp_bound hx (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  have hfac3 : (3 : ℕ).factorial = 6 := by decide
  have hfac4 : (4 : ℕ).factorial = 24 := by decide
  have hfac5 : (5 : ℕ).factorial = 120 := by decide
  rw [hfac3, hfac4, hfac5] at h
  norm_num at h
  exact h.trans_eq (by ring)

/-- Exact lower logarithmic coverage: `5305 / 128 ≤ log (10¹⁸)`. -/
theorem gv_tLo_le_log_1e18 : (5305 / 128 : ℝ) ≤ Real.log ((10 ^ 18 : ℕ) : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hsplit : Real.exp (5305 / 128 : ℝ) = Real.exp 1 ^ 41 * Real.exp (57 / 128 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have he_hi : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp 1 ^ 41 ≤ (27183 / 10000 : ℝ) ^ 41 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he_hi 41
  have hsm := (abs_le.mp (exp_bound_small5 (x := 57 / 128) (by norm_num))).2
  norm_num at hsm
  rw [hsplit]
  have hmul : Real.exp 1 ^ 41 * Real.exp (57 / 128 : ℝ) ≤
      (27183 / 10000 : ℝ) ^ 41 * (1 + 57 / 128 + (57 / 128) ^ 2 / 2 + (57 / 128) ^ 3 / 6 +
        (57 / 128) ^ 4 / 24 + (57 / 128) ^ 5 / 100) :=
    mul_le_mul hpow (by linarith) (Real.exp_pos _).le (by positivity)
  refine hmul.trans ?_
  norm_num

/-- Exact upper logarithmic coverage: `log (10¹⁹) ≤ 5601 / 128`. -/
theorem log_1e19_le_gv_tHi : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ (5601 / 128 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hsplit : Real.exp (5601 / 128 : ℝ) = Real.exp 1 ^ 44 * Real.exp (-(31 / 128 : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have he_lo : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (27182 / 10000 : ℝ) ^ 44 ≤ Real.exp 1 ^ 44 :=
    pow_le_pow_left₀ (by norm_num) he_lo 44
  have hsm := (abs_le.mp (exp_bound_small5 (x := -(31 / 128)) (by norm_num))).1
  norm_num at hsm
  rw [hsplit]
  have hmul : (27182 / 10000 : ℝ) ^ 44 * (1 - 31 / 128 + (31 / 128) ^ 2 / 2 - (31 / 128) ^ 3 / 6 +
        (31 / 128) ^ 4 / 24 - (31 / 128) ^ 5 / 100) ≤ Real.exp 1 ^ 44 * Real.exp (-(31 / 128 : ℝ)) :=
    mul_le_mul hpow (by linarith) (by norm_num) (pow_nonneg (Real.exp_pos 1).le 44)
  refine le_trans ?_ hmul
  norm_num

/-! ### 2. Soundness of Pure-`Nat` `1/γ`-Weighted Midpoint Error (`checkGVMidErrWeightedRatQ30`, `gvMidErr800_ok`) -/

private lemma nat_shiftLeft30_div_add_one_ge {a d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((Nat.add (Nat.div (Nat.shiftLeft a 30) d) 1 : ℕ) : ℝ) / Q30R' := by
  have hQpos : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2 := (nat_div_real_bounds (Nat.shiftLeft a 30) d hd).2
  have hdiv := div_le_div_of_nonneg_right h2.le hQpos.le
  have hL : ((Nat.shiftLeft a 30 : ℕ) : ℝ) / (d : ℝ) / Q30R' = (a : ℝ) / (d : ℝ) := by
    rw [nat_shiftLeft_mul]; unfold Q30R'; push_cast; field_simp [hdR.ne']; ring
  have hR : (((Nat.shiftLeft a 30 / d : ℕ) : ℝ) + 1) / Q30R' =
      ((Nat.add (Nat.div (Nat.shiftLeft a 30) d) 1 : ℕ) : ℝ) / Q30R' := by
    rw [nat_add_eq, nat_div_eq]; push_cast; rfl
  rw [hL, hR] at hdiv
  exact hdiv

/-- Exact single-box soundness of `gvBoxWeightedErrQ30`:
    for any box `b` of multiplicity `1` with `b.lower = loNum / den ≥ 1` and `b.upper = hiNum / den`,
    `2 * boxHalfWidth b * gvBoxLipWeight H Tmax b ≤ gvBoxWeightedErrQ30 H tMaxNum den loNum hiNum / 2^30`. -/
theorem gvBoxWeightedErrQ30_sound {H tMaxNum den loNum hiNum : ℕ} {Tmax : ℝ} {b : Buthe.ZeroBox}
    (hH : 0 < H) (hden : 0 < den) (hlo_ge : den ≤ loNum) (hlo_le : loNum ≤ hiNum)
    (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    (hb_lo : (b.lower : ℝ) = (loNum : ℝ) / (den : ℝ))
    (hb_hi : (b.upper : ℝ) = (hiNum : ℝ) / (den : ℝ))
    (hb_mult : b.multiplicity = 1) :
    2 * ((b.multiplicity : ℝ) * boxHalfWidth b * gvBoxLipWeight (H : ℝ) Tmax b) ≤
      (gvBoxWeightedErrQ30 H tMaxNum den loNum hiNum : ℝ) / Q30R' := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hloPos : 0 < loNum := Nat.lt_of_lt_of_le hden hlo_ge
  have hloR : (0 : ℝ) < (loNum : ℝ) := Nat.cast_pos.mpr hloPos
  have hHR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hge1 : (1 : ℝ) ≤ (b.lower : ℝ) := by
    rw [hb_lo, one_le_div hdenR]; exact_mod_cast hlo_ge
  have hwid : 2 * boxHalfWidth b = ((Nat.sub hiNum loNum : ℕ) : ℝ) / (den : ℝ) := by
    unfold boxHalfWidth
    rw [hb_lo, hb_hi, nat_sub_eq, Nat.cast_sub hlo_le]; ring
  set wNum : ℕ := Nat.sub hiNum loNum
  have hw_nn : (0 : ℝ) ≤ (wNum : ℝ) := Nat.cast_nonneg wNum
  have hlip : gvBoxLipWeight (H : ℝ) Tmax b =
      Tmax * (2 * (den : ℝ) / (loNum : ℝ) + 2 / (H : ℝ)) +
      (4 * (den : ℝ) ^ 2 / (loNum : ℝ) ^ 2 + 200 / (H : ℝ) ^ 2) := by
    unfold gvBoxLipWeight
    rw [ite_eq_left_iff.mpr (fun hn => absurd hge1 hn), hb_lo]
    field_simp [hdenR.ne', hloR.ne', hHR.ne']
  have hlhs_eq : 2 * ((b.multiplicity : ℝ) * boxHalfWidth b * gvBoxLipWeight (H : ℝ) Tmax b) =
      (wNum : ℝ) / (den : ℝ) * gvBoxLipWeight (H : ℝ) Tmax b := by
    rw [hb_mult, Nat.cast_one, one_mul]
    have : 2 * (boxHalfWidth b * gvBoxLipWeight (H : ℝ) Tmax b) =
        (2 * boxHalfWidth b) * gvBoxLipWeight (H : ℝ) Tmax b := by ring
    rw [this, hwid]
  rw [hlhs_eq, hlip]
  have hsplit : (wNum : ℝ) / (den : ℝ) *
        (Tmax * (2 * (den : ℝ) / (loNum : ℝ) + 2 / (H : ℝ)) +
          (4 * (den : ℝ) ^ 2 / (loNum : ℝ) ^ 2 + 200 / (H : ℝ) ^ 2)) =
      Tmax * ((wNum : ℝ) * 2 / (loNum : ℝ)) +
      Tmax * ((wNum : ℝ) * 2 / ((den : ℝ) * (H : ℝ))) +
      ((wNum : ℝ) * (den : ℝ) * 4) / ((loNum : ℝ) * (loNum : ℝ)) +
      ((wNum : ℝ) * 200) / ((den : ℝ) * ((H : ℝ) * (H : ℝ))) := by
    field_simp [hdenR.ne', hloR.ne', hHR.ne']; ring
  rw [hsplit]
  have ht1 : Tmax * ((wNum : ℝ) * 2 / (loNum : ℝ)) ≤
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum tMaxNum) 2) 30) loNum) 1 : ℕ) : ℝ) / Q30R' := by
    have h1 : Tmax * ((wNum : ℝ) * 2 / (loNum : ℝ)) ≤
        ((Nat.mul (Nat.mul wNum tMaxNum) 2 : ℕ) : ℝ) / (loNum : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hTle (by positivity : 0 ≤ (wNum : ℝ) * 2 / (loNum : ℝ))
      refine hm.trans_eq ?_; simp only [nat_mul_eq]; push_cast; ring
    exact h1.trans (nat_shiftLeft30_div_add_one_ge hloPos)
  have ht2 : Tmax * ((wNum : ℝ) * 2 / ((den : ℝ) * (H : ℝ))) ≤
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum tMaxNum) 2) 30) (Nat.mul den H)) 1 : ℕ) : ℝ) / Q30R' := by
    have h1 : Tmax * ((wNum : ℝ) * 2 / ((den : ℝ) * (H : ℝ))) ≤
        ((Nat.mul (Nat.mul wNum tMaxNum) 2 : ℕ) : ℝ) / ((Nat.mul den H : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hTle (by positivity : 0 ≤ (wNum : ℝ) * 2 / ((den : ℝ) * (H : ℝ)))
      refine hm.trans_eq ?_; simp only [nat_mul_eq]; push_cast; ring
    exact h1.trans (nat_shiftLeft30_div_add_one_ge (Nat.mul_pos hden hH))
  have ht3 : ((wNum : ℝ) * (den : ℝ) * 4) / ((loNum : ℝ) * (loNum : ℝ)) ≤
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum den) 4) 30) (Nat.mul loNum loNum)) 1 : ℕ) : ℝ) / Q30R' := by
    have heq : ((wNum : ℝ) * (den : ℝ) * 4) / ((loNum : ℝ) * (loNum : ℝ)) =
        ((Nat.mul (Nat.mul wNum den) 4 : ℕ) : ℝ) / ((Nat.mul loNum loNum : ℕ) : ℝ) := by
      simp only [nat_mul_eq]; push_cast; ring
    rw [heq]; exact nat_shiftLeft30_div_add_one_ge (Nat.mul_pos hloPos hloPos)
  have ht4 : ((wNum : ℝ) * 200) / ((den : ℝ) * ((H : ℝ) * (H : ℝ))) ≤
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul wNum 200) 30) (Nat.mul den (Nat.mul H H))) 1 : ℕ) : ℝ) / Q30R' := by
    have heq : ((wNum : ℝ) * 200) / ((den : ℝ) * ((H : ℝ) * (H : ℝ))) =
        ((Nat.mul wNum 200 : ℕ) : ℝ) / ((Nat.mul den (Nat.mul H H) : ℕ) : ℝ) := by
      simp only [nat_mul_eq]; push_cast; ring
    rw [heq]; exact nat_shiftLeft30_div_add_one_ge (Nat.mul_pos hden (Nat.mul_pos hH hH))
  have hrhs : (gvBoxWeightedErrQ30 H tMaxNum den loNum hiNum : ℝ) / Q30R' =
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum tMaxNum) 2) 30) loNum) 1 : ℕ) : ℝ) / Q30R' +
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum tMaxNum) 2) 30) (Nat.mul den H)) 1 : ℕ) : ℝ) / Q30R' +
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum den) 4) 30) (Nat.mul loNum loNum)) 1 : ℕ) : ℝ) / Q30R' +
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul wNum 200) 30) (Nat.mul den (Nat.mul H H))) 1 : ℕ) : ℝ) / Q30R' := by
    unfold gvBoxWeightedErrQ30
    dsimp only [wNum]
    simp only [nat_add_eq]; push_cast; ring
  rw [hrhs]
  linarith

private lemma sumGVMidErrRatAux_sound {H tMaxNum den : ℕ} {Tmax : ℝ}
    (hH : 0 < H) (hden : 0 < den) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ)) :
    ∀ (boxes : List (ℕ × ℕ)) (acc s : ℕ),
      sumGVMidErrRatAux H tMaxNum den boxes acc = some s →
      (acc : ℝ) / Q30R' + gvMidErrConstWeighted (H : ℝ) (boxes.map (wideBoxOfRat den)) Tmax ≤
        (s : ℝ) / Q30R' := by
  intro boxes
  induction boxes with
  | nil =>
    intro acc s hs
    simp only [sumGVMidErrRatAux, Option.some.injEq] at hs
    subst hs; simp [gvMidErrConstWeighted]
  | cons p rest ih =>
    intro acc s hs
    rcases p with ⟨a, b⟩
    simp only [sumGVMidErrRatAux] at hs
    split at hs
    · cases hs
    · rename_i hcond
      have hge : den ≤ a := by
        have : ¬ (a < den ∨ b < a) := by simpa [Bool.or_eq_true, Nat.blt_eq] using hcond
        omega
      have hle : a ≤ b := by
        have : ¬ (a < den ∨ b < a) := by simpa [Bool.or_eq_true, Nat.blt_eq] using hcond
        omega
      have hstep := ih _ _ hs
      have h1 := gvBoxWeightedErrQ30_sound hH hden hge hle hT0 hTle
        (b := wideBoxOfRat den (a, b))
        (by simp [wideBoxOfRat]) (by simp [wideBoxOfRat]) (by simp [wideBoxOfRat])
      have hacc : ((Nat.add acc (gvBoxWeightedErrQ30 H tMaxNum den a b) : ℕ) : ℝ) / Q30R' =
          (acc : ℝ) / Q30R' + (gvBoxWeightedErrQ30 H tMaxNum den a b : ℝ) / Q30R' := by
        rw [nat_add_eq]; push_cast; ring
      rw [hacc] at hstep
      simp only [gvMidErrConstWeighted, List.map_cons, List.sum_cons, mul_add] at hstep ⊢
      linarith

/-- **Generic Pure-`Nat` Weighted Midpoint Error Soundness** for ANY wide-box list `(a, b) / den`
    and ANY cutoff height `H`: if `checkGVMidErrWeightedRatQ30 H tMaxNum den limQ30 boxes = true`,
    then `gvMidErrConstWeighted H (boxes.map (wideBoxOfRat den)) Tmax ≤ limQ30 / 2^30`. -/
theorem checkGVMidErrWeightedRatQ30_sound {H tMaxNum den limQ30 : ℕ} {Tmax : ℝ}
    (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    {boxes : List (ℕ × ℕ)}
    (hok : checkGVMidErrWeightedRatQ30 H tMaxNum den limQ30 boxes = true) :
    gvMidErrConstWeighted (H : ℝ) (boxes.map (wideBoxOfRat den)) Tmax ≤ (limQ30 : ℝ) / Q30R' := by
  unfold checkGVMidErrWeightedRatQ30 at hok
  split at hok
  · cases hok
  · rename_i hne
    have hH : 0 < H := by
      have : ¬ (H = 0 ∨ den = 0) := by simpa [Bool.or_eq_true, Nat.beq_eq] using hne
      omega
    have hden : 0 < den := by
      have : ¬ (H = 0 ∨ den = 0) := by simpa [Bool.or_eq_true, Nat.beq_eq] using hne
      omega
    cases hres : sumGVMidErrRatAux H tMaxNum den boxes 0 with
    | none => rw [hres] at hok; simp at hok
    | some s =>
      rw [hres] at hok
      have hs_le : s ≤ limQ30 := by simpa [Nat.ble_eq] using hok
      have hsound := sumGVMidErrRatAux_sound hH hden hT0 hTle boxes 0 s hres
      simp only [Nat.cast_zero, zero_div, zero_add] at hsound
      have hle : (s : ℝ) / Q30R' ≤ (limQ30 : ℝ) / Q30R' :=
        div_le_div_of_nonneg_right (by exact_mod_cast hs_le) (by unfold Q30R'; positivity)
      exact hsound.trans hle

private lemma sumGVMidErrBracketsAux_sound {H tMaxNum : ℕ} {Tmax : ℝ}
    (hH : 0 < H) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ)) :
    ∀ (bs : List Bracket) (acc s : ℕ),
      sumGVMidErrBracketsAux H tMaxNum bs acc = some s →
      (acc : ℝ) / Q30R' + gvMidErrConstWeighted (H : ℝ) (bs.map ZetaWindow.simpleBox) Tmax ≤
        (s : ℝ) / Q30R' := by
  intro bs
  induction bs with
  | nil =>
    intro acc s hs
    simp only [sumGVMidErrBracketsAux, Option.some.injEq] at hs
    subst hs; simp [gvMidErrConstWeighted]
  | cons b rest ih =>
    intro acc s hs
    simp only [sumGVMidErrBracketsAux] at hs
    split at hs
    · cases hs
    · rename_i hcond
      set den80 : ℕ := Nat.shiftLeft 1 80
      have hden80_pos : 0 < den80 := by dsimp only [den80]; decide
      have hge : den80 ≤ b.lo := by
        have : ¬ (b.lo < den80 ∨ b.hi < b.lo) := by simpa [Bool.or_eq_true, Nat.blt_eq] using hcond
        omega
      have hle : b.lo ≤ b.hi := by
        have : ¬ (b.lo < den80 ∨ b.hi < b.lo) := by simpa [Bool.or_eq_true, Nat.blt_eq] using hcond
        omega
      have hden80_eq : (den80 : ℝ) = (2 : ℝ) ^ 80 := by
        dsimp only [den80]; rw [nat_shiftLeft_mul]; push_cast; ring
      have hstep := ih _ _ hs
      have h1 := gvBoxWeightedErrQ30_sound hH hden80_pos hge hle hT0 hTle
        (b := ZetaWindow.simpleBox b)
        (by simp [ZetaWindow.simpleBox, ZetaWindow.q80, hden80_eq])
        (by simp [ZetaWindow.simpleBox, ZetaWindow.q80, hden80_eq])
        (by simp [ZetaWindow.simpleBox])
      have hacc : ((Nat.add acc (gvBoxWeightedErrQ30 H tMaxNum den80 b.lo b.hi) : ℕ) : ℝ) / Q30R' =
          (acc : ℝ) / Q30R' + (gvBoxWeightedErrQ30 H tMaxNum den80 b.lo b.hi : ℝ) / Q30R' := by
        rw [nat_add_eq]; push_cast; ring
      rw [hacc] at hstep
      simp only [gvMidErrConstWeighted, List.map_cons, List.sum_cons, mul_add] at hstep ⊢
      linarith

/-- **Certified `1/γ`-Weighted Midpoint Error on All `800` Zeros of `Prefix1184` at `H = 3.15 × 10¹⁰`, `x ≤ 10¹⁹`**:
    strictly `≤ 3200 / 2³⁰ < 3 × 10⁻⁶` (directly from `gvMidErr800_ok`!). -/
theorem gvMidErr800_1e19_le :
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ)
      (brackets800.map ZetaWindow.simpleBox) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤
      3200 / Q30R' := by
  have hok := gvMidErr800_ok
  unfold checkGVMidErrBrackets800 at hok
  cases hres : sumGVMidErrBracketsAux 31500000000 44 brackets800 0 with
  | none => rw [hres] at hok; simp at hok
  | some s =>
    rw [hres] at hok
    have hs_le : s ≤ 3200 := by simpa [Nat.ble_eq] using hok
    have hlog0 : 0 ≤ Real.log ((10 ^ 19 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
    have hlog44 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ (44 : ℕ) := by
      have := log_1e19_le_gv_tHi; push_cast; linarith
    have hsound := sumGVMidErrBracketsAux_sound (by decide : 0 < 31500000000) hlog0 hlog44
      brackets800 0 s hres
    simp only [Nat.cast_zero, zero_div, zero_add] at hsound
    have hle : (s : ℝ) / Q30R' ≤ 3200 / Q30R' :=
      div_le_div_of_nonneg_right (by exact_mod_cast hs_le) (by unfold Q30R'; positivity)
    exact hsound.trans hle

/-! ### 3. Sharp Approximation `gvKM_pos, gvKm_pos ≈ 1 / s` & Soundness of `gvCoeffs300_ok` -/

/-- Exact approximation `‖gvKM_pos σ H s - 1 / s‖ ≤ 55 / H` and
    `‖gvKm_pos σ H s - 1 / s‖ ≤ 63 / H` for low/mid zeros (`‖s‖ ≤ H / 50`). -/
theorem norm_gvK_pos_sub_inv_le {σ H : ℝ} {s : ℂ}
    (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H) (hs0 : s ≠ 0) (hsH : ‖s‖ ≤ H / 50) :
    ‖gvKM_pos σ H s - 1 / s‖ ≤ 55 / H ∧
    ‖gvKm_pos σ H s - 1 / s‖ ≤ 63 / H := by
  have hHpos : 0 < H := by linarith
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
  set u : ℂ := 2 * (Real.pi : ℂ) * s / (H : ℂ)
  have hu_ne : u ≠ 0 := by
    dsimp only [u]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hs0) hHC
  have hu_norm : ‖u‖ = 2 * Real.pi * ‖s‖ / H := by
    dsimp only [u]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hHpos]
  have hpi4 : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hu_le : ‖u‖ ≤ 1 / 4 := by
    rw [hu_norm, div_le_iff₀ hHpos]; nlinarith [Real.pi_pos, norm_nonneg s]
  have hAM_eq : gvAM H s = (1 / s) * cBernPos u := by
    unfold gvAM
    rw [cBernPos_eq_of_ne hu_ne]
    dsimp only [u]
    have hneg : -(2 * (Real.pi : ℂ) * s / (H : ℂ)) = -2 * (Real.pi : ℂ) * s / (H : ℂ) := by ring
    rw [hneg]
    field_simp [hs0, hHC]
  have hAM_err : ‖gvAM H s - 1 / s‖ ≤ 51 / H := by
    rw [hAM_eq, show (1 / s) * cBernPos u - 1 / s = (1 / s) * (cBernPos u - 1) by ring,
      norm_mul, norm_div, norm_one]
    have hlip := norm_cBernPos_sub_le hu_le (by simp : ‖(0 : ℂ)‖ ≤ 1 / 4)
    rw [cBernPos_zero, sub_zero] at hlip
    have h1 : (1 / ‖s‖) * ‖cBernPos u - 1‖ ≤ (1 / ‖s‖) * (8 * ‖u‖) :=
      mul_le_mul_of_nonneg_left hlip (by positivity)
    have h2 : (1 / ‖s‖) * (8 * ‖u‖) = 16 * Real.pi / H := by
      rw [hu_norm]; field_simp [(norm_pos_iff.mpr hs0).ne', hHpos.ne']; ring
    have h3 : 16 * Real.pi / H ≤ 51 / H := div_le_div_of_nonneg_right (by linarith) hHpos.le
    linarith
  have hBM_err : ‖gvBM σ H s‖ ≤ 4 / H := by
    unfold gvBM
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
    have hcB_le2 : ‖cBernPos u‖ ≤ 2 := by
      have hden := norm_cBernDenom_ge_half hu_le
      rw [cBernPos, norm_inv]
      calc ‖cBernDenom u‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
        _ = 2 := by norm_num
    have ha_pos : 0 < 2 * Real.pi * σ / H := by positivity
    have ha_le1 : 2 * Real.pi * σ / H ≤ 1 := by rw [div_le_one hHpos]; nlinarith
    have hb_le2 : bernPos (2 * Real.pi * σ / H) ≤ 2 := by nlinarith [bernPos_sub_one_le ha_pos ha_le1]
    have hb_nn : 0 ≤ bernPos (2 * Real.pi * σ / H) := (lt_trans zero_lt_one (one_lt_bernPos ha_pos)).le
    have hsub : ‖cBernPos u - (bernPos (2 * Real.pi * σ / H) : ℂ)‖ ≤ 4 := by
      have h1 := norm_sub_le (cBernPos u) (bernPos (2 * Real.pi * σ / H) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb_nn] at h1
      linarith
    calc 1 / H * ‖cBernPos u - (bernPos (2 * Real.pi * σ / H) : ℂ)‖
        ≤ 1 / H * 4 := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 4 / H := by ring
  have hKM : ‖gvKM_pos σ H s - 1 / s‖ ≤ 55 / H := by
    unfold gvKM_pos
    rw [show gvAM H s + gvBM σ H s - 1 / s = (gvAM H s - 1 / s) + gvBM σ H s by ring]
    have hsum : (51 : ℝ) / H + 4 / H = 55 / H := by ring
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨hKM, ?_⟩
  have hKm_eq : gvKm_pos σ H s - 1 / s =
      (gvKM_pos σ H s - 1 / s) - 2 * (Real.pi : ℂ) / (H : ℂ) -
        2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ)) := by
    unfold gvKm_pos gvKM_pos gvAm gvBm; ring
  have h2piH : ‖2 * (Real.pi : ℂ) / (H : ℂ)‖ ≤ 7 / H := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hHpos]
    exact div_le_div_of_nonneg_right (by linarith) hHpos.le
  have hlin : ‖2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ))‖ ≤ 1 / H := by
    have hsσ : ‖s - (σ : ℂ)‖ ≤ H / 50 + 2 := by
      have h1 := norm_sub_le s (σ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0] at h1
      linarith
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos, div_mul_eq_mul_div,
      div_le_div_iff₀ (sq_pos_of_pos hHpos) hHpos]
    have hpi2 : 2 * Real.pi * ‖s - (σ : ℂ)‖ ≤ 7 * (H / 50 + 2) :=
      mul_le_mul (by linarith) hsσ (norm_nonneg _) (by norm_num)
    nlinarith [hpi2, hH]
  rw [hKm_eq]
  have t1 := norm_sub_le ((gvKM_pos σ H s - 1 / s) - 2 * (Real.pi : ℂ) / (H : ℂ))
    (2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ)))
  have t2 := norm_sub_le (gvKM_pos σ H s - 1 / s) (2 * (Real.pi : ℂ) / (H : ℂ))
  have hsum63 : (55 : ℝ) / H + 7 / H + 1 / H = 63 / H := by ring
  linarith

private def GVCoeffApproxM (σ H : ℝ) (b : Bracket) (z : ℕ × ℕ) : Prop :=
  14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601 ∧
  ‖b30CC z‖ ≤ 1 ∧
  ‖b30CC z - (-gvKM_pos σ H ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I))‖ ≤ 530 / Q30R'

private def GVCoeffApproxm (σ H : ℝ) (b : Bracket) (z : ℕ × ℕ) : Prop :=
  14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601 ∧
  ‖b30CC z‖ ≤ 1 ∧
  ‖b30CC z - gvKm_pos σ H ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 530 / Q30R'

private lemma checkRecip_sound {g30 rP rN iP iN : ℕ}
    (hg14 : Nat.mul 14 Q30N ≤ g30)
    (hok :
      let reP := Nat.add (Nat.shiftRight rP 1) (Nat.shiftRight (Nat.mul iN g30) 30)
      let reN := Nat.add (Nat.shiftRight rN 1) (Nat.shiftRight (Nat.mul iP g30) 30)
      let imP := Nat.add (Nat.shiftRight iP 1) (Nat.shiftRight (Nat.mul rP g30) 30)
      let imN := Nat.add (Nat.shiftRight iN 1) (Nat.shiftRight (Nat.mul rN g30) 30)
      let errRe := natDiff reP (Nat.add reN Q30N)
      let errIm := natDiff imP imN
      let tol := Nat.add (Nat.shiftRight (Nat.mul g30 256) 30) 64
      (Nat.ble errRe tol && Nat.ble errIm tol) = true) :
    let g : ℝ := (g30 : ℝ) / Q30R'
    let w : ℂ := ⟨((rP : ℝ) - (rN : ℝ)) / Q30R', ((iP : ℝ) - (iN : ℝ)) / Q30R'⟩
    ‖w - 1 / ((1 / 2 : ℂ) + (g : ℂ) * I)‖ ≤ 525 / Q30R' := by
  intro g w
  have hQpos : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  have hQeq : (Q30N : ℝ) = Q30R' := by unfold Q30N Q30R'; norm_num
  have hg_ge14 : (14 : ℝ) ≤ g := by
    dsimp only [g]; rw [le_div_iff₀ hQpos]
    have h1 : ((14 * Q30N : ℕ) : ℝ) ≤ (g30 : ℝ) := by exact_mod_cast hg14
    push_cast at h1; rw [hQeq] at h1; linarith
  have hg_pos : 0 < g := by linarith
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨hRe_ok, hIm_ok⟩ := hok
  set reP := Nat.add (Nat.shiftRight rP 1) (Nat.shiftRight (Nat.mul iN g30) 30)
  set reN := Nat.add (Nat.shiftRight rN 1) (Nat.shiftRight (Nat.mul iP g30) 30)
  set imP := Nat.add (Nat.shiftRight iP 1) (Nat.shiftRight (Nat.mul rP g30) 30)
  set imN := Nat.add (Nat.shiftRight iN 1) (Nat.shiftRight (Nat.mul rN g30) 30)
  set tol := Nat.add (Nat.shiftRight (Nat.mul g30 256) 30) 64
  have htol_le : (tol : ℝ) ≤ 256 * g + 64 := by
    have h1 := (nat_shiftRight_bounds (g30 * 256) 30).1
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hcast] at h1
    have h2 : ((g30 * 256 : ℕ) : ℝ) / Q30R' = 256 * g := by dsimp only [g]; push_cast; ring
    rw [h2] at h1
    dsimp only [tol]; rw [nat_add_eq, nat_mul_eq]; push_cast; linarith
  have hshift1 : ∀ a b : ℕ, |(((Nat.shiftRight a 1 : ℕ) : ℝ) - ((Nat.shiftRight b 1 : ℕ) : ℝ)) -
      ((a : ℝ) - (b : ℝ)) / 2| ≤ 1 := fun a b => by
    have ⟨ha1, ha2⟩ := nat_shiftRight_bounds a 1
    have ⟨hb1, hb2⟩ := nat_shiftRight_bounds b 1
    have h2 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at ha1 ha2 hb1 hb2
    rw [abs_le]; constructor <;> linarith
  have hshift30 : ∀ a b : ℕ, |(((Nat.shiftRight (Nat.mul a g30) 30 : ℕ) : ℝ) -
      ((Nat.shiftRight (Nat.mul b g30) 30 : ℕ) : ℝ)) - ((a : ℝ) - (b : ℝ)) * g| ≤ 1 := fun a b => by
    have ⟨ha1, ha2⟩ := nat_shiftRight_bounds (a * g30) 30
    have ⟨hb1, hb2⟩ := nat_shiftRight_bounds (b * g30) 30
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hcast] at ha1 ha2 hb1 hb2
    have hae : ((a * g30 : ℕ) : ℝ) / Q30R' = (a : ℝ) * g := by dsimp only [g]; push_cast; ring
    have hbe : ((b * g30 : ℕ) : ℝ) / Q30R' = (b : ℝ) * g := by dsimp only [g]; push_cast; ring
    rw [hae] at ha1 ha2; rw [hbe] at hb1 hb2
    rw [nat_mul_eq, nat_mul_eq, abs_le]; constructor <;> linarith
  set s0 : ℂ := (1 / 2 : ℂ) + (g : ℂ) * I
  have hprod_re : (w * s0 - 1).re * Q30R' =
      ((rP : ℝ) - (rN : ℝ)) / 2 + ((iN : ℝ) - (iP : ℝ)) * g - Q30R' := by
    simp [w, s0]; field_simp [hQpos.ne']; ring
  have hprod_im : (w * s0 - 1).im * Q30R' =
      ((iP : ℝ) - (iN : ℝ)) / 2 + ((rP : ℝ) - (rN : ℝ)) * g := by
    simp [w, s0]; field_simp [hQpos.ne']; ring
  have hRe_nat : |(reP : ℝ) - ((reN : ℝ) + Q30R')| ≤ (tol : ℝ) := by
    have h1 : (natDiff reP (Nat.add reN Q30N) : ℝ) ≤ (tol : ℝ) := by exact_mod_cast hRe_ok
    rw [natDiff_val, nat_add_eq, Nat.cast_add, hQeq] at h1; exact h1
  have hIm_nat : |(imP : ℝ) - (imN : ℝ)| ≤ (tol : ℝ) := by
    have h1 : (natDiff imP imN : ℝ) ≤ (tol : ℝ) := by exact_mod_cast hIm_ok
    rw [natDiff_val] at h1; exact h1
  have hRe_err : |(w * s0 - 1).re| ≤ (256 * g + 66) / Q30R' := by
    rw [le_div_iff₀ hQpos, ← abs_of_pos hQpos, ← abs_mul, hprod_re]
    set d1 : ℝ := (((Nat.shiftRight rP 1 : ℕ) : ℝ) - ((Nat.shiftRight rN 1 : ℕ) : ℝ)) - ((rP : ℝ) - (rN : ℝ)) / 2
    set d2 : ℝ := (((Nat.shiftRight (Nat.mul iN g30) 30 : ℕ) : ℝ) -
        ((Nat.shiftRight (Nat.mul iP g30) 30 : ℕ) : ℝ)) - ((iN : ℝ) - (iP : ℝ)) * g
    have hdiff : ((rP : ℝ) - (rN : ℝ)) / 2 + ((iN : ℝ) - (iP : ℝ)) * g - Q30R' =
        ((reP : ℝ) - ((reN : ℝ) + Q30R')) - d1 - d2 := by
      dsimp only [reP, reN, d1, d2]; simp only [nat_add_eq]; push_cast; ring
    rw [hdiff]
    have h1 : |d1| ≤ 1 := hshift1 rP rN
    have h2 : |d2| ≤ 1 := hshift30 iN iP
    have t1 : |((reP : ℝ) - ((reN : ℝ) + Q30R')) - d1 - d2| ≤ |((reP : ℝ) - ((reN : ℝ) + Q30R')) - d1| + |d2| :=
      abs_sub _ _
    have t2 : |((reP : ℝ) - ((reN : ℝ) + Q30R')) - d1| ≤ |(reP : ℝ) - ((reN : ℝ) + Q30R')| + |d1| :=
      abs_sub _ _
    linarith only [t1, t2, hRe_nat, htol_le, h1, h2]
  have hIm_err : |(w * s0 - 1).im| ≤ (256 * g + 66) / Q30R' := by
    rw [le_div_iff₀ hQpos, ← abs_of_pos hQpos, ← abs_mul, hprod_im]
    set d1 : ℝ := (((Nat.shiftRight iP 1 : ℕ) : ℝ) - ((Nat.shiftRight iN 1 : ℕ) : ℝ)) - ((iP : ℝ) - (iN : ℝ)) / 2
    set d2 : ℝ := (((Nat.shiftRight (Nat.mul rP g30) 30 : ℕ) : ℝ) -
        ((Nat.shiftRight (Nat.mul rN g30) 30 : ℕ) : ℝ)) - ((rP : ℝ) - (rN : ℝ)) * g
    have hdiff : ((iP : ℝ) - (iN : ℝ)) / 2 + ((rP : ℝ) - (rN : ℝ)) * g =
        ((imP : ℝ) - (imN : ℝ)) - d1 - d2 := by
      dsimp only [imP, imN, d1, d2]; simp only [nat_add_eq]; push_cast; ring
    rw [hdiff]
    have h1 : |d1| ≤ 1 := hshift1 iP iN
    have h2 : |d2| ≤ 1 := hshift30 rP rN
    have t1 : |((imP : ℝ) - (imN : ℝ)) - d1 - d2| ≤ |((imP : ℝ) - (imN : ℝ)) - d1| + |d2| :=
      abs_sub _ _
    have t2 : |((imP : ℝ) - (imN : ℝ)) - d1| ≤ |(imP : ℝ) - (imN : ℝ)| + |d1| :=
      abs_sub _ _
    linarith only [t1, t2, hIm_nat, htol_le, h1, h2]
  have hnorm_prod : ‖w * s0 - 1‖ ≤ (512 * g + 132) / Q30R' := by
    have h := Complex.norm_le_abs_re_add_abs_im (w * s0 - 1)
    linarith
  have hs0_ge : g ≤ ‖s0‖ := by
    have h := Complex.abs_im_le_norm s0
    have him : s0.im = g := by simp [s0]
    rw [him, abs_of_pos hg_pos] at h; exact h
  have hs0_ne : s0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiv_eq : w - 1 / s0 = (w * s0 - 1) / s0 := by field_simp [hs0_ne]
  rw [hdiv_eq, norm_div]
  calc ‖w * s0 - 1‖ / ‖s0‖
      ≤ ((512 * g + 132) / Q30R') / g :=
        div_le_div₀ (by positivity) hnorm_prod hg_pos hs0_ge
    _ = (512 + 132 / g) / Q30R' := by field_simp [hg_pos.ne', hQpos.ne']
    _ ≤ 525 / Q30R' := by
        refine div_le_div_of_nonneg_right ?_ hQpos.le
        have : 132 / g ≤ 132 / 14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hg_ge14
        linarith

private lemma splitNeg_eq (x : ℕ) :
    ((if Nat.ble x B_C30 then Nat.sub B_C30 x else 0 : ℕ) : ℝ) -
      ((if Nat.ble x B_C30 then 0 else Nat.sub x B_C30 : ℕ) : ℝ) = -((x : ℝ) - (B_C30 : ℝ)) := by
  by_cases h : x ≤ B_C30
  · have hb : Nat.ble x B_C30 = true := Nat.ble_eq.mpr h
    simp only [hb, ↓reduceIte, Nat.cast_zero, sub_zero, nat_sub_eq, Nat.cast_sub h]; ring
  · have hb : Nat.ble x B_C30 = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    have hle : B_C30 ≤ x := by omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_sub, nat_sub_eq, Nat.cast_sub hle]

private lemma splitPos_eq (x : ℕ) :
    ((if Nat.ble B_C30 x then Nat.sub x B_C30 else 0 : ℕ) : ℝ) -
      ((if Nat.ble B_C30 x then 0 else Nat.sub B_C30 x : ℕ) : ℝ) = (x : ℝ) - (B_C30 : ℝ) := by
  by_cases h : B_C30 ≤ x
  · have hb : Nat.ble B_C30 x = true := Nat.ble_eq.mpr h
    simp only [hb, ↓reduceIte, Nat.cast_zero, sub_zero, nat_sub_eq, Nat.cast_sub h]
  · have hb : Nat.ble B_C30 x = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    have hle : x ≤ B_C30 := by omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_sub, nat_sub_eq, Nat.cast_sub hle]; ring

private lemma checkOneGVCoeff_sound {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2)
    {b : Bracket} {cM cm : ℕ × ℕ}
    (hok : checkOneGVCoeff b cM cm = true) :
    GVCoeffApproxM σ ((31500000000 : ℕ) : ℝ) b cM ∧
    GVCoeffApproxm σ ((31500000000 : ℕ) : ℝ) b cm := by
  unfold checkOneGVCoeff at hok
  dsimp only at hok
  set g30 := Nat.shiftRight (Nat.add b.lo b.hi) 51
  by_cases hgr : (Nat.blt g30 (Nat.mul 14 Q30N) || Nat.blt (Nat.mul 600 Q30N) g30) = true
  · rw [hgr] at hok; simp at hok
  · rw [Bool.eq_false_iff.mpr hgr] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hfits : (!VerifiedBatch.fits cM || !VerifiedBatch.fits cm) = true
    · rw [hfits] at hok; simp at hok
    · rw [Bool.eq_false_iff.mpr hfits] at hok
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      have hg14 : Nat.mul 14 Q30N ≤ g30 := by
        have : ¬ (g30 < Nat.mul 14 Q30N ∨ Nat.mul 600 Q30N < g30) := by
          simpa [Bool.or_eq_true, Nat.blt_eq] using hgr
        omega
      have hg600 : g30 ≤ Nat.mul 600 Q30N := by
        have : ¬ (g30 < Nat.mul 14 Q30N ∨ Nat.mul 600 Q30N < g30) := by
          simpa [Bool.or_eq_true, Nat.blt_eq] using hgr
        omega
      have hQpos : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
      have hQeq : (Q30N : ℝ) = Q30R' := by unfold Q30N Q30R'; norm_num
      set γ : ℝ := boxMid (ZetaWindow.simpleBox b)
      set g : ℝ := (g30 : ℝ) / Q30R'
      have hg_bounds : 0 ≤ γ - g ∧ γ - g ≤ 1 / Q30R' := by
        have ⟨h1, h2⟩ := nat_shiftRight_bounds (b.lo + b.hi) 51
        have hcast51 : ((2 ^ 51 : ℕ) : ℝ) = (2 : ℝ) ^ 51 := by norm_num
        rw [hcast51] at h1 h2
        have hγeq : γ = (((b.lo + b.hi : ℕ) : ℝ) / (2 : ℝ) ^ 51) / Q30R' := by
          dsimp only [γ]; rw [boxMid_simpleBox]; unfold Q30R'; ring
        rw [hγeq]; dsimp only [g, g30]; rw [nat_add_eq]
        constructor
        · have := div_le_div_of_nonneg_right h1 hQpos.le; linarith
        · have := div_le_div_of_nonneg_right h2.le hQpos.le; rw [add_div] at this; linarith
      have hg_ge14 : (14 : ℝ) ≤ g := by
        dsimp only [g]; rw [le_div_iff₀ hQpos]
        have : ((14 * Q30N : ℕ) : ℝ) ≤ (g30 : ℝ) := by exact_mod_cast hg14
        push_cast at this; rw [hQeq] at this; linarith
      have hg_le600 : g ≤ 600 := by
        dsimp only [g]; rw [div_le_iff₀ hQpos]
        have : (g30 : ℝ) ≤ ((600 * Q30N : ℕ) : ℝ) := by exact_mod_cast hg600
        push_cast at this; rw [hQeq] at this; linarith
      have hγ_ge14 : (14 : ℝ) ≤ γ := by linarith [hg_bounds.1]
      have hγ_le601 : γ ≤ 601 := by
        have hq : 1 / Q30R' ≤ 1 := by unfold Q30R'; norm_num
        linarith [hg_bounds.2]
      set s0 : ℂ := (1 / 2 : ℂ) + (g : ℂ) * I
      set s  : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
      have hs0_ge14 : (14 : ℝ) ≤ ‖s0‖ := by
        have h := Complex.abs_im_le_norm s0
        have him : s0.im = g := by simp [s0]
        rw [him, abs_of_pos (by linarith)] at h; linarith
      have hs_ge14 : (14 : ℝ) ≤ ‖s‖ := by
        have h := Complex.abs_im_le_norm s
        have him : s.im = γ := by simp [s]
        rw [him, abs_of_pos (by linarith)] at h; linarith
      have hs0_ne : s0 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hs_ne : s ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv_diff : ‖1 / s0 - 1 / s‖ ≤ 1 / Q30R' := by
        have hdiff : 1 / s0 - 1 / s = ((γ - g : ℝ) : ℂ) * I / (s0 * s) := by
          have : s - s0 = ((γ - g : ℝ) : ℂ) * I := by dsimp only [s, s0]; push_cast; ring
          rw [← this]; field_simp [hs0_ne, hs_ne]
        rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hg_bounds.1, Complex.norm_I, mul_one]
        calc (γ - g) / (‖s0‖ * ‖s‖)
            ≤ (1 / Q30R') / (14 * 14) :=
              div_le_div₀ (by positivity) hg_bounds.2 (by norm_num) (by nlinarith)
          _ ≤ 1 / Q30R' := by
              rw [div_le_iff₀ (by norm_num)]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hQpos.le]
      have hs_leH : ‖s‖ ≤ ((31500000000 : ℕ) : ℝ) / 50 := by
        have hreim := Complex.norm_le_abs_re_add_abs_im s
        have hre : s.re = 1 / 2 := by simp [s]
        have him : s.im = γ := by simp [s]
        rw [hre, him, abs_of_pos (by norm_num), abs_of_pos (by linarith)] at hreim
        push_cast; linarith
      have ⟨hKM_inv, hKm_inv⟩ := norm_gvK_pos_sub_inv_le hσ0 hσ2 (by norm_num) hs_ne hs_leH
      have h55H : (55 : ℝ) / ((31500000000 : ℕ) : ℝ) ≤ 2 / Q30R' := by unfold Q30R'; norm_num
      have h63H : (63 : ℝ) / ((31500000000 : ℕ) : ℝ) ≤ 3 / Q30R' := by unfold Q30R'; norm_num
      have hM_rec := checkRecip_sound hg14 (Bool.and_eq_true_iff.mpr hok.1)
      have hm_rec := checkRecip_sound hg14 (Bool.and_eq_true_iff.mpr hok.2)
      have hwM_eq : (⟨(((if Nat.ble cM.1 B_C30 then Nat.sub B_C30 cM.1 else 0 : ℕ) : ℝ) -
            ((if Nat.ble cM.1 B_C30 then 0 else Nat.sub cM.1 B_C30 : ℕ) : ℝ)) / Q30R',
            (((if Nat.ble cM.2 B_C30 then Nat.sub B_C30 cM.2 else 0 : ℕ) : ℝ) -
            ((if Nat.ble cM.2 B_C30 then 0 else Nat.sub cM.2 B_C30 : ℕ) : ℝ)) / Q30R'⟩ : ℂ) = -b30CC cM := by
        apply Complex.ext
        · simp only [b30CC, b30CVal, Complex.neg_re]; rw [splitNeg_eq, neg_div]
        · simp only [b30CC, b30CVal, Complex.neg_im]; rw [splitNeg_eq, neg_div]
      have hwm_eq : (⟨(((if Nat.ble B_C30 cm.1 then Nat.sub cm.1 B_C30 else 0 : ℕ) : ℝ) -
            ((if Nat.ble B_C30 cm.1 then 0 else Nat.sub B_C30 cm.1 : ℕ) : ℝ)) / Q30R',
            (((if Nat.ble B_C30 cm.2 then Nat.sub cm.2 B_C30 else 0 : ℕ) : ℝ) -
            ((if Nat.ble B_C30 cm.2 then 0 else Nat.sub B_C30 cm.2 : ℕ) : ℝ)) / Q30R'⟩ : ℂ) = b30CC cm := by
        apply Complex.ext
        · simp only [b30CC, b30CVal]; rw [splitPos_eq]
        · simp only [b30CC, b30CVal]; rw [splitPos_eq]
      dsimp only at hM_rec hm_rec
      rw [hwM_eq] at hM_rec
      rw [hwm_eq] at hm_rec
      change ‖-b30CC cM - 1 / s0‖ ≤ 525 / Q30R' at hM_rec
      change ‖b30CC cm - 1 / s0‖ ≤ 525 / Q30R' at hm_rec
      have hM_err : ‖b30CC cM - (-gvKM_pos σ ((31500000000 : ℕ) : ℝ) s)‖ ≤ 530 / Q30R' := by
        have hneg : ‖b30CC cM - (-gvKM_pos σ ((31500000000 : ℕ) : ℝ) s)‖ =
            ‖(-b30CC cM) - gvKM_pos σ ((31500000000 : ℕ) : ℝ) s‖ := by
          rw [show b30CC cM - (-gvKM_pos σ ((31500000000 : ℕ) : ℝ) s) =
            -((-b30CC cM) - gvKM_pos σ ((31500000000 : ℕ) : ℝ) s) by ring, norm_neg]
        rw [hneg]
        have htri1 := norm_add_le ((-b30CC cM) - 1 / s0) (1 / s0 - gvKM_pos σ ((31500000000 : ℕ) : ℝ) s)
        have htri2 := norm_add_le (1 / s0 - 1 / s) (1 / s - gvKM_pos σ ((31500000000 : ℕ) : ℝ) s)
        rw [sub_add_sub_cancel] at htri1 htri2
        rw [norm_sub_rev] at hKM_inv
        linarith
      have hm_err : ‖b30CC cm - gvKm_pos σ ((31500000000 : ℕ) : ℝ) s‖ ≤ 530 / Q30R' := by
        have htri1 := norm_add_le (b30CC cm - 1 / s0) (1 / s0 - gvKm_pos σ ((31500000000 : ℕ) : ℝ) s)
        have htri2 := norm_add_le (1 / s0 - 1 / s) (1 / s - gvKm_pos σ ((31500000000 : ℕ) : ℝ) s)
        rw [sub_add_sub_cancel] at htri1 htri2
        rw [norm_sub_rev] at hKm_inv
        linarith
      have h1s : ‖(1 : ℂ) / s‖ ≤ 1 / 14 := by
        rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by norm_num) hs_ge14
      have h530 : (530 : ℝ) / Q30R' ≤ 1 / 100 := by unfold Q30R'; norm_num
      have hM_norm : ‖b30CC cM‖ ≤ 1 := by
        have h1 := norm_sub_norm_le (-b30CC cM) (1 / s0)
        rw [norm_neg] at h1
        have h1s0 : ‖(1 : ℂ) / s0‖ ≤ 1 / 14 := by
          rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by norm_num) hs0_ge14
        linarith
      have hm_norm : ‖b30CC cm‖ ≤ 1 := by
        have h1 := norm_sub_norm_le (b30CC cm) (1 / s0)
        have h1s0 : ‖(1 : ℂ) / s0‖ ≤ 1 / 14 := by
          rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by norm_num) hs0_ge14
        linarith
      exact ⟨⟨hγ_ge14, hγ_le601, hM_norm, hM_err⟩, ⟨hγ_ge14, hγ_le601, hm_norm, hm_err⟩⟩

theorem checkGVCoeffList_sound {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∀ (bs : List Bracket) (cMs cms : List (ℕ × ℕ)),
      checkGVCoeffList bs cMs cms = true →
      List.Forall₂ (GVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) bs cMs ∧
      List.Forall₂ (GVCoeffApproxm σ ((31500000000 : ℕ) : ℝ)) bs cms := by
  intro bs
  induction bs with
  | nil =>
    intro cMs cms h
    cases cMs <;> cases cms <;> simp [checkGVCoeffList] at h ⊢
  | cons b rest ih =>
    intro cMs cms h
    cases cMs with
    | nil => simp [checkGVCoeffList] at h
    | cons m ms =>
      cases cms with
      | nil => simp [checkGVCoeffList] at h
      | cons p ps =>
        simp only [checkGVCoeffList, Bool.and_eq_true] at h
        have ⟨hM0, hm0⟩ := checkOneGVCoeff_sound hσ0 hσ2 h.1
        have ⟨hM1, hm1⟩ := ih ms ps h.2
        exact ⟨List.Forall₂.cons hM0 hM1, List.Forall₂.cons hm0 hm1⟩

/-! ### 4. Rotor Multiplication, Dot-Product & 96-Bit Dyadic Tree Soundness on `(10¹⁸, 10¹⁹]` -/

private lemma cn48ToB30_spec {x96 : ℕ} (hx : x96 ≤ 2 ^ 140) :
    |b30RVal (cn48ToB30 (cosSinPos48 x96)).1 - Real.cos ((x96 : ℝ) / Q96R)| ≤ 2 / Q30R' ∧
    |b30RVal (cn48ToB30 (cosSinPos48 x96)).2 - Real.sin ((x96 : ℝ) / Q96R)| ≤ 2 / Q30R' := by
  have ⟨hre, him⟩ := cosSinPos48_spec hx
  have hQ : Q48R = (2 : ℝ) ^ 18 * Q30R' := by unfold Q48R Q48 Q30R'; norm_num
  have hstep : ∀ (u : ℕ) (v : ℝ), |v| ≤ 1 → |n48Val u - v| ≤ 224 / Q48R →
      |b30RVal (Nat.sub (Nat.shiftRight u 18) B48_SHIFT18_DIFF) - v| ≤ 2 / Q30R' := by
    intro u v hv huv
    have h224 : 224 / Q48R ≤ 1 / Q30R' := by rw [hQ]; unfold Q30R'; norm_num
    have hu_abs : |n48Val u| ≤ 2 := by
      linarith only [abs_sub_abs_le_abs_sub (n48Val u) v, hv, huv, h224,
        (show (1 : ℝ) / Q30R' ≤ 1 by unfold Q30R'; norm_num)]
    have hge_diff : B48_SHIFT18_DIFF ≤ Nat.shiftRight u 18 := by
      have hlo : (B48 : ℝ) - 2 * Q48R ≤ (u : ℝ) := by
        unfold n48Val B48R at hu_abs
        have := (abs_le.mp hu_abs).1
        rw [le_div_iff₀ Q48R_pos] at this; linarith
      have hloN : B48 - 2 * Q48 ≤ u := by
        have h1 : (B48 : ℝ) - 2 * (Q48 : ℝ) ≤ (u : ℝ) := by unfold Q48R at hlo; linarith
        have hle : 2 * Q48 ≤ B48 := by unfold B48 Q48; decide
        have : ((B48 - 2 * Q48 : ℕ) : ℝ) ≤ (u : ℝ) := by rw [Nat.cast_sub hle]; push_cast; exact h1
        exact_mod_cast this
      rw [nat_shiftRight_div]
      have hdiv_ge : (B48 - 2 * Q48) / 2 ^ 18 ≤ u / 2 ^ 18 := Nat.div_le_div_right hloN
      have hconst : B48_SHIFT18_DIFF ≤ (B48 - 2 * Q48) / 2 ^ 18 := by
        unfold B48_SHIFT18_DIFF B_ROT B48 Q48; decide
      exact hconst.trans hdiv_ge
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds u 18
    have hcast18 : ((2 ^ 18 : ℕ) : ℝ) = (2 : ℝ) ^ 18 := by norm_num
    rw [hcast18] at hs1 hs2
    have hdiff_eq : (B48_SHIFT18_DIFF : ℝ) + (B_ROT : ℝ) = (B48 : ℝ) / (2 : ℝ) ^ 18 := by
      unfold B48_SHIFT18_DIFF B_ROT B48; norm_num
    have hsub_val : b30RVal (Nat.sub (Nat.shiftRight u 18) B48_SHIFT18_DIFF) =
        (((Nat.shiftRight u 18 : ℕ) : ℝ) - (B48 : ℝ) / (2 : ℝ) ^ 18) / Q30R' := by
      unfold b30RVal; rw [nat_sub_eq, Nat.cast_sub hge_diff]; linarith [hdiff_eq]
    have hclose : |b30RVal (Nat.sub (Nat.shiftRight u 18) B48_SHIFT18_DIFF) - n48Val u| ≤ 1 / Q30R' := by
      rw [hsub_val]
      have hn : n48Val u = ((u : ℝ) / (2 : ℝ) ^ 18 - (B48 : ℝ) / (2 : ℝ) ^ 18) / Q30R' := by
        unfold n48Val B48R; rw [hQ]; ring
      rw [hn, ← sub_div, abs_div, abs_of_pos (by unfold Q30R'; positivity : (0 : ℝ) < Q30R')]
      exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) (by unfold Q30R'; positivity)
    have htri := abs_sub_le (b30RVal (Nat.sub (Nat.shiftRight u 18) B48_SHIFT18_DIFF)) (n48Val u) v
    linarith
  dsimp only [cn48ToB30]
  exact ⟨hstep (cosSinPos48 x96).re (Real.cos ((x96 : ℝ) / Q96R)) (Real.abs_cos_le_one _) hre,
    hstep (cosSinPos48 x96).im (Real.sin ((x96 : ℝ) / Q96R)) (Real.abs_sin_le_one _) him⟩

private lemma rotMulR_sound {z w : ℕ × ℕ} {a b eps : ℝ}
    (heps : eps ≤ 1 / 100)
    (hz : ‖b30RC z - Complex.exp ((a : ℂ) * I)‖ ≤ eps)
    (hw : ‖b30RC w - Complex.exp ((b : ℂ) * I)‖ ≤ 5 / Q30R') :
    ‖b30RC (rotMulR z w) - Complex.exp (((a + b : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R' := by
  have hzn : ‖b30RC z‖ ≤ 1 + eps := by
    have := norm_sub_norm_le (b30RC z) (Complex.exp ((a : ℂ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  have hwn : ‖b30RC w‖ ≤ 1 + 5 / Q30R' := by
    have := norm_sub_norm_le (b30RC w) (Complex.exp ((b : ℂ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  have hprod_err : ‖b30RC z * b30RC w - Complex.exp (((a + b : ℝ) : ℂ) * I)‖ ≤ eps + 6 / Q30R' := by
    have hexp : Complex.exp (((a + b : ℝ) : ℂ) * I) =
        Complex.exp ((a : ℂ) * I) * Complex.exp ((b : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    have hsp : b30RC z * b30RC w - Complex.exp ((a : ℂ) * I) * Complex.exp ((b : ℂ) * I) =
        b30RC z * (b30RC w - Complex.exp ((b : ℂ) * I)) +
        (b30RC z - Complex.exp ((a : ℂ) * I)) * Complex.exp ((b : ℂ) * I) := by ring
    rw [hsp]
    calc ‖_‖ ≤ ‖b30RC z‖ * ‖b30RC w - Complex.exp ((b : ℂ) * I)‖ +
          ‖b30RC z - Complex.exp ((a : ℂ) * I)‖ * ‖Complex.exp ((b : ℂ) * I)‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ (1 + eps) * (5 / Q30R') + eps * 1 := by
            rw [Complex.norm_exp_ofReal_mul_I]
            exact add_le_add (mul_le_mul hzn hw (norm_nonneg _) (by linarith [norm_nonneg (b30RC z)]))
              (mul_le_mul_of_nonneg_right hz (by norm_num))
      _ ≤ eps + 6 / Q30R' := by nlinarith only [heps, (show (0 : ℝ) < Q30R' by unfold Q30R'; positivity)]
  have hprod_norm : ‖b30RC z * b30RC w‖ ≤ 2 := by
    rw [norm_mul]
    have hq : (5 : ℝ) / Q30R' ≤ 1 / 100 := by unfold Q30R'; norm_num
    nlinarith only [hzn, hwn, heps, hq, norm_nonneg (b30RC z), norm_nonneg (b30RC w)]
  have hre_abs : |(b30RC z * b30RC w).re| ≤ 2 := (Complex.abs_re_le_norm _).trans hprod_norm
  have him_abs : |(b30RC z * b30RC w).im| ≤ 2 := (Complex.abs_im_le_norm _).trans hprod_norm
  have hB : (B_ROT : ℝ) = (2 : ℝ) ^ 32 := by unfold B_ROT; norm_num
  have hre_id : (((Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.shiftLeft (Nat.add z.2 w.2) 32)) (Nat.shiftLeft 1 62) : ℕ) : ℝ) -
      ((Nat.add (Nat.mul z.2 w.2) (Nat.shiftLeft (Nat.add z.1 w.1) 32) : ℕ) : ℝ)) =
      (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).re + 4) := by
    simp only [b30RC, b30RVal, Complex.mul_re, nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, Q30R', hB]
    push_cast; ring
  have him_id : (((Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.2) (Nat.mul z.2 w.1)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62) : ℕ) : ℝ) -
      ((Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32 : ℕ) : ℝ)) =
      (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).im + 4) := by
    simp only [b30RC, b30RVal, Complex.mul_im, nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, Q30R', hB]
    push_cast; ring
  have hre_le : Nat.add (Nat.mul z.2 w.2) (Nat.shiftLeft (Nat.add z.1 w.1) 32) ≤
      Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.shiftLeft (Nat.add z.2 w.2) 32)) (Nat.shiftLeft 1 62) := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).re + 4) :=
      mul_nonneg (by positivity) (by linarith only [(abs_le.mp hre_abs).1])
    have h2 : ((Nat.add (Nat.mul z.2 w.2) (Nat.shiftLeft (Nat.add z.1 w.1) 32) : ℕ) : ℝ) ≤
        ((Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.shiftLeft (Nat.add z.2 w.2) 32)) (Nat.shiftLeft 1 62) : ℕ) : ℝ) := by
      linarith only [hre_id, h1]
    exact_mod_cast h2
  have him_le : Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32 ≤
      Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.2) (Nat.mul z.2 w.1)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62) := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).im + 4) :=
      mul_nonneg (by positivity) (by linarith only [(abs_le.mp him_abs).1])
    have h2 : ((Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32 : ℕ) : ℝ) ≤
        ((Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.2) (Nat.mul z.2 w.1)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62) : ℕ) : ℝ) := by
      linarith only [him_id, h1]
    exact_mod_cast h2
  have hround_re : |b30RVal (rotMulR z w).1 - (b30RC z * b30RC w).re| ≤ 1 / Q30R' := by
    unfold rotMulR b30RVal; dsimp only
    set N := Nat.sub (Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.shiftLeft (Nat.add z.2 w.2) 32)) (Nat.shiftLeft 1 62))
      (Nat.add (Nat.mul z.2 w.2) (Nat.shiftLeft (Nat.add z.1 w.1) 32))
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds N 30
    have hN : (N : ℝ) = (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).re + 4) := by
      dsimp only [N]; rw [nat_sub_eq, Nat.cast_sub hre_le, hre_id]
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hN, hcast] at hs1 hs2
    have hdiv : (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).re + 4) / Q30R' =
        Q30R' * (b30RC z * b30RC w).re + (B_ROT : ℝ) := by unfold Q30R'; rw [hB]; ring
    rw [hdiv] at hs1 hs2
    have heq : (((Nat.shiftRight N 30 : ℕ) : ℝ) - (B_ROT : ℝ)) / Q30R' - (b30RC z * b30RC w).re =
        (((Nat.shiftRight N 30 : ℕ) : ℝ) - (Q30R' * (b30RC z * b30RC w).re + (B_ROT : ℝ))) / Q30R' := by
      field_simp [(by unfold Q30R'; positivity : Q30R' ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (by unfold Q30R'; positivity : (0 : ℝ) < Q30R')]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [hs1, hs2])
      (by unfold Q30R'; positivity)
  have hround_im : |b30RVal (rotMulR z w).2 - (b30RC z * b30RC w).im| ≤ 1 / Q30R' := by
    unfold rotMulR b30RVal; dsimp only
    set N := Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.2) (Nat.mul z.2 w.1)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62))
      (Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32)
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds N 30
    have hN : (N : ℝ) = (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).im + 4) := by
      dsimp only [N]; rw [nat_sub_eq, Nat.cast_sub him_le, him_id]
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hN, hcast] at hs1 hs2
    have hdiv : (2 : ℝ) ^ 60 * ((b30RC z * b30RC w).im + 4) / Q30R' =
        Q30R' * (b30RC z * b30RC w).im + (B_ROT : ℝ) := by unfold Q30R'; rw [hB]; ring
    rw [hdiv] at hs1 hs2
    have heq : (((Nat.shiftRight N 30 : ℕ) : ℝ) - (B_ROT : ℝ)) / Q30R' - (b30RC z * b30RC w).im =
        (((Nat.shiftRight N 30 : ℕ) : ℝ) - (Q30R' * (b30RC z * b30RC w).im + (B_ROT : ℝ))) / Q30R' := by
      field_simp [(by unfold Q30R'; positivity : Q30R' ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (by unfold Q30R'; positivity : (0 : ℝ) < Q30R')]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [hs1, hs2])
      (by unfold Q30R'; positivity)
  have hround : ‖b30RC (rotMulR z w) - b30RC z * b30RC w‖ ≤ 2 / Q30R' := by
    have h := Complex.norm_le_abs_re_add_abs_im (b30RC (rotMulR z w) - b30RC z * b30RC w)
    have hre1 : (b30RC (rotMulR z w) - b30RC z * b30RC w).re = b30RVal (rotMulR z w).1 - (b30RC z * b30RC w).re := rfl
    have him1 : (b30RC (rotMulR z w) - b30RC z * b30RC w).im = b30RVal (rotMulR z w).2 - (b30RC z * b30RC w).im := rfl
    rw [hre1, him1] at h; linarith only [h, hround_re, hround_im]
  have htri : ‖b30RC (rotMulR z w) - Complex.exp (((a + b : ℝ) : ℂ) * I)‖ ≤
      ‖b30RC (rotMulR z w) - b30RC z * b30RC w‖ + ‖b30RC z * b30RC w - Complex.exp (((a + b : ℝ) : ℂ) * I)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (b30RC (rotMulR z w) - b30RC z * b30RC w)
      (b30RC z * b30RC w - Complex.exp (((a + b : ℝ) : ℂ) * I))
  linarith only [htri, hround, hprod_err]

private lemma rotMulL_sound {z w : ℕ × ℕ} {a b eps : ℝ}
    (heps : eps ≤ 1 / 100)
    (hz : ‖b30RC z - Complex.exp ((a : ℂ) * I)‖ ≤ eps)
    (hw : ‖b30RC w - Complex.exp ((b : ℂ) * I)‖ ≤ 5 / Q30R') :
    ‖b30RC (rotMulL z w) - Complex.exp (((a - b : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R' := by
  have hw_conj : ‖starRingEnd ℂ (b30RC w) - Complex.exp (((-b : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R' := by
    have hc : Complex.exp (((-b : ℝ) : ℂ) * I) = starRingEnd ℂ (Complex.exp ((b : ℂ) * I)) := by
      rw [← Complex.exp_conj]; congr 1; simp
    rw [hc, ← map_sub, Complex.norm_conj]; exact hw
  have hzn : ‖b30RC z‖ ≤ 1 + eps := by
    have := norm_sub_norm_le (b30RC z) (Complex.exp ((a : ℂ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  have hwn : ‖starRingEnd ℂ (b30RC w)‖ ≤ 1 + 5 / Q30R' := by
    rw [Complex.norm_conj]
    have := norm_sub_norm_le (b30RC w) (Complex.exp ((b : ℂ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  set prod := b30RC z * starRingEnd ℂ (b30RC w)
  have hprod_err : ‖prod - Complex.exp (((a - b : ℝ) : ℂ) * I)‖ ≤ eps + 6 / Q30R' := by
    have hexp : Complex.exp (((a - b : ℝ) : ℂ) * I) =
        Complex.exp ((a : ℂ) * I) * Complex.exp (((-b : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    have hsp : prod - Complex.exp ((a : ℂ) * I) * Complex.exp (((-b : ℝ) : ℂ) * I) =
        b30RC z * (starRingEnd ℂ (b30RC w) - Complex.exp (((-b : ℝ) : ℂ) * I)) +
        (b30RC z - Complex.exp ((a : ℂ) * I)) * Complex.exp (((-b : ℝ) : ℂ) * I) := by
      dsimp only [prod]; ring
    rw [hsp]
    calc ‖_‖ ≤ ‖b30RC z‖ * ‖starRingEnd ℂ (b30RC w) - Complex.exp (((-b : ℝ) : ℂ) * I)‖ +
          ‖b30RC z - Complex.exp ((a : ℂ) * I)‖ * ‖Complex.exp (((-b : ℝ) : ℂ) * I)‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ (1 + eps) * (5 / Q30R') + eps * 1 := by
            rw [Complex.norm_exp_ofReal_mul_I]
            exact add_le_add (mul_le_mul hzn hw_conj (norm_nonneg _) (by linarith [norm_nonneg (b30RC z)]))
              (mul_le_mul_of_nonneg_right hz (by norm_num))
      _ ≤ eps + 6 / Q30R' := by nlinarith only [heps, (show (0 : ℝ) < Q30R' by unfold Q30R'; positivity)]
  have hprod_norm : ‖prod‖ ≤ 2 := by
    dsimp only [prod]; rw [norm_mul]
    have hq : (5 : ℝ) / Q30R' ≤ 1 / 100 := by unfold Q30R'; norm_num
    nlinarith only [hzn, hwn, heps, hq, norm_nonneg (b30RC z), norm_nonneg (starRingEnd ℂ (b30RC w))]
  have hre_abs : |prod.re| ≤ 2 := (Complex.abs_re_le_norm _).trans hprod_norm
  have him_abs : |prod.im| ≤ 2 := (Complex.abs_im_le_norm _).trans hprod_norm
  have hB : (B_ROT : ℝ) = (2 : ℝ) ^ 32 := by unfold B_ROT; norm_num
  have hre_id : (((Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.mul z.2 w.2)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62) : ℕ) : ℝ) -
      ((Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32 : ℕ) : ℝ)) =
      (2 : ℝ) ^ 60 * (prod.re + 4) := by
    simp only [prod, b30RC, b30RVal, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, Q30R', hB]; push_cast; ring
  have him_id : (((Nat.add (Nat.add (Nat.mul z.2 w.1) (Nat.shiftLeft (Nat.add z.1 w.2) 32)) (Nat.shiftLeft 1 62) : ℕ) : ℝ) -
      ((Nat.add (Nat.mul z.1 w.2) (Nat.shiftLeft (Nat.add z.2 w.1) 32) : ℕ) : ℝ)) =
      (2 : ℝ) ^ 60 * (prod.im + 4) := by
    simp only [prod, b30RC, b30RVal, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      nat_add_eq, nat_mul_eq, nat_shiftLeft_mul, Q30R', hB]; push_cast; ring
  have hre_le : Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32 ≤
      Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.mul z.2 w.2)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62) := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 * (prod.re + 4) :=
      mul_nonneg (by positivity) (by linarith only [(abs_le.mp hre_abs).1])
    have h2 : ((Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32 : ℕ) : ℝ) ≤
        ((Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.mul z.2 w.2)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62) : ℕ) : ℝ) := by
      linarith only [hre_id, h1]
    exact_mod_cast h2
  have him_le : Nat.add (Nat.mul z.1 w.2) (Nat.shiftLeft (Nat.add z.2 w.1) 32) ≤
      Nat.add (Nat.add (Nat.mul z.2 w.1) (Nat.shiftLeft (Nat.add z.1 w.2) 32)) (Nat.shiftLeft 1 62) := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 * (prod.im + 4) :=
      mul_nonneg (by positivity) (by linarith only [(abs_le.mp him_abs).1])
    have h2 : ((Nat.add (Nat.mul z.1 w.2) (Nat.shiftLeft (Nat.add z.2 w.1) 32) : ℕ) : ℝ) ≤
        ((Nat.add (Nat.add (Nat.mul z.2 w.1) (Nat.shiftLeft (Nat.add z.1 w.2) 32)) (Nat.shiftLeft 1 62) : ℕ) : ℝ) := by
      linarith only [him_id, h1]
    exact_mod_cast h2
  have hround_re : |b30RVal (rotMulL z w).1 - prod.re| ≤ 1 / Q30R' := by
    unfold rotMulL b30RVal; dsimp only
    set N := Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.mul z.2 w.2)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62))
      (Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32)
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds N 30
    have hN : (N : ℝ) = (2 : ℝ) ^ 60 * (prod.re + 4) := by
      dsimp only [N]; rw [nat_sub_eq, Nat.cast_sub hre_le, hre_id]
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hN, hcast] at hs1 hs2
    have hdiv : (2 : ℝ) ^ 60 * (prod.re + 4) / Q30R' = Q30R' * prod.re + (B_ROT : ℝ) := by
      unfold Q30R'; rw [hB]; ring
    rw [hdiv] at hs1 hs2
    have heq : (((Nat.shiftRight N 30 : ℕ) : ℝ) - (B_ROT : ℝ)) / Q30R' - prod.re =
        (((Nat.shiftRight N 30 : ℕ) : ℝ) - (Q30R' * prod.re + (B_ROT : ℝ))) / Q30R' := by
      field_simp [(by unfold Q30R'; positivity : Q30R' ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (by unfold Q30R'; positivity : (0 : ℝ) < Q30R')]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [hs1, hs2])
      (by unfold Q30R'; positivity)
  have hround_im : |b30RVal (rotMulL z w).2 - prod.im| ≤ 1 / Q30R' := by
    unfold rotMulL b30RVal; dsimp only
    set N := Nat.sub (Nat.add (Nat.add (Nat.mul z.2 w.1) (Nat.shiftLeft (Nat.add z.1 w.2) 32)) (Nat.shiftLeft 1 62))
      (Nat.add (Nat.mul z.1 w.2) (Nat.shiftLeft (Nat.add z.2 w.1) 32))
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds N 30
    have hN : (N : ℝ) = (2 : ℝ) ^ 60 * (prod.im + 4) := by
      dsimp only [N]; rw [nat_sub_eq, Nat.cast_sub him_le, him_id]
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = Q30R' := by unfold Q30R'; norm_num
    rw [hN, hcast] at hs1 hs2
    have hdiv : (2 : ℝ) ^ 60 * (prod.im + 4) / Q30R' = Q30R' * prod.im + (B_ROT : ℝ) := by
      unfold Q30R'; rw [hB]; ring
    rw [hdiv] at hs1 hs2
    have heq : (((Nat.shiftRight N 30 : ℕ) : ℝ) - (B_ROT : ℝ)) / Q30R' - prod.im =
        (((Nat.shiftRight N 30 : ℕ) : ℝ) - (Q30R' * prod.im + (B_ROT : ℝ))) / Q30R' := by
      field_simp [(by unfold Q30R'; positivity : Q30R' ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (by unfold Q30R'; positivity : (0 : ℝ) < Q30R')]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [hs1, hs2])
      (by unfold Q30R'; positivity)
  have hround : ‖b30RC (rotMulL z w) - prod‖ ≤ 2 / Q30R' := by
    have h := Complex.norm_le_abs_re_add_abs_im (b30RC (rotMulL z w) - prod)
    have hre1 : (b30RC (rotMulL z w) - prod).re = b30RVal (rotMulL z w).1 - prod.re := rfl
    have him1 : (b30RC (rotMulL z w) - prod).im = b30RVal (rotMulL z w).2 - prod.im := rfl
    rw [hre1, him1] at h; linarith only [h, hround_re, hround_im]
  have htri : ‖b30RC (rotMulL z w) - Complex.exp (((a - b : ℝ) : ℂ) * I)‖ ≤
      ‖b30RC (rotMulL z w) - prod‖ + ‖prod - Complex.exp (((a - b : ℝ) : ℂ) * I)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (b30RC (rotMulL z w) - prod)
      (prod - Complex.exp (((a - b : ℝ) : ℂ) * I))
  linarith only [htri, hround, hprod_err]

private lemma dotReAux_exact :
    ∀ (rots cs : List (ℕ × ℕ)) (accP accN : ℕ),
      rots.length = cs.length →
      let res := dotReAux rots cs accP accN
      ((res.1 : ℝ) - (res.2 : ℝ)) =
        ((accP : ℝ) - (accN : ℝ)) +
          (2 : ℝ) ^ 60 * (List.zipWith (fun z c => (b30RC z * b30CC c).re) rots cs).sum := by
  intro rots
  induction rots with
  | nil =>
    intro cs accP accN hlen
    cases cs with
    | nil => simp [dotReAux]
    | cons _ _ => simp at hlen
  | cons z zs ih =>
    intro cs accP accN hlen
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [dotReAux, List.zipWith_cons_cons, List.sum_cons]
      have hrec := ih cs'
        (Nat.add accP (Nat.add (Nat.mul z.1 c.1) (Nat.add (Nat.shiftLeft c.2 32) (Nat.shiftLeft z.2 30))))
        (Nat.add accN (Nat.add (Nat.mul z.2 c.2) (Nat.add (Nat.shiftLeft c.1 32) (Nat.shiftLeft z.1 30))))
        hlen
      rw [hrec]
      have hterm : ((Nat.add accP (Nat.add (Nat.mul z.1 c.1) (Nat.add (Nat.shiftLeft c.2 32) (Nat.shiftLeft z.2 30))) : ℕ) : ℝ) -
          ((Nat.add accN (Nat.add (Nat.mul z.2 c.2) (Nat.add (Nat.shiftLeft c.1 32) (Nat.shiftLeft z.1 30))) : ℕ) : ℝ) =
          ((accP : ℝ) - (accN : ℝ)) + (2 : ℝ) ^ 60 * (b30RC z * b30CC c).re := by
        simp only [b30RC, b30CC, b30RVal, b30CVal, Complex.mul_re, nat_add_eq, nat_mul_eq,
          nat_shiftLeft_mul, Q30R', B_ROT, B_C30]
        push_cast; ring
      rw [hterm]; ring

private def gvDyadicA (d aIdx : ℕ) : ℝ :=
  5305 / 128 + (aIdx : ℝ) * (37 / (16 * (2 : ℝ) ^ d))

private def gvDyadicMid (d aIdx : ℕ) : ℝ :=
  5305 / 128 + (2 * (aIdx : ℝ) + 1) * (37 / (32 * (2 : ℝ) ^ d))

private lemma gvDyadicMid_left (d aIdx : ℕ) :
    gvDyadicMid (d + 1) (2 * aIdx) = gvDyadicMid d aIdx - 37 / (64 * (2 : ℝ) ^ d) := by
  unfold gvDyadicMid; push_cast; rw [pow_succ]; ring

private lemma gvDyadicMid_right (d aIdx : ℕ) :
    gvDyadicMid (d + 1) (2 * aIdx + 1) = gvDyadicMid d aIdx + 37 / (64 * (2 : ℝ) ^ d) := by
  unfold gvDyadicMid; push_cast; rw [pow_succ]; ring

private lemma gvDyadicA_double (d aIdx : ℕ) :
    gvDyadicA (d + 1) (2 * aIdx) = gvDyadicA d aIdx := by
  unfold gvDyadicA; push_cast; rw [pow_succ]; ring

private lemma gvDyadicA_mid (d aIdx : ℕ) :
    gvDyadicA (d + 1) (2 * aIdx + 1) = gvDyadicMid d aIdx := by
  unfold gvDyadicA gvDyadicMid; push_cast; rw [pow_succ]; ring

private lemma gvDyadicA_double_succ (d aIdx : ℕ) :
    gvDyadicA (d + 1) (2 * aIdx + 2) = gvDyadicA d (aIdx + 1) := by
  unfold gvDyadicA; push_cast; rw [pow_succ]; ring

private lemma gvBoxSum_lip_active300 {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2)
    (h55 : ∀ b ∈ active300, 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601) :
    let H : ℝ := (31500000000 : ℕ)
    |(-gvBoxSumM σ H (Real.exp t₁) (active300.map ZetaWindow.simpleBox)) -
      (-gvBoxSumM σ H (Real.exp t₂) (active300.map ZetaWindow.simpleBox))| ≤ (6001 / 10 : ℝ) * |t₁ - t₂| ∧
    |gvBoxSumm σ H (Real.exp t₁) (active300.map ZetaWindow.simpleBox) -
      gvBoxSumm σ H (Real.exp t₂) (active300.map ZetaWindow.simpleBox)| ≤ (6001 / 10 : ℝ) * |t₁ - t₂| := by
  intro H
  have hgen : ∀ (K : ℂ → ℂ)
      (hK : ∀ b ∈ active300, boxMid (ZetaWindow.simpleBox b) *
        ‖K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 6001 / 6000),
      |2 * ((active300.map ZetaWindow.simpleBox).map fun b =>
          (b.multiplicity : ℝ) * (Complex.exp (((boxClampedMid H b * t₁ : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum -
       2 * ((active300.map ZetaWindow.simpleBox).map fun b =>
          (b.multiplicity : ℝ) * (Complex.exp (((boxClampedMid H b * t₂ : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum| ≤ (6001 / 10 : ℝ) * |t₁ - t₂| := by
    intro K hK
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : ∀ (bs : List Bracket),
        (∀ b ∈ bs, 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601) →
        (∀ b ∈ bs, boxMid (ZetaWindow.simpleBox b) *
          ‖K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 6001 / 6000) →
        |((bs.map ZetaWindow.simpleBox).map fun b =>
            (b.multiplicity : ℝ) * (Complex.exp (((boxClampedMid H b * t₁ : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum -
         ((bs.map ZetaWindow.simpleBox).map fun b =>
            (b.multiplicity : ℝ) * (Complex.exp (((boxClampedMid H b * t₂ : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum| ≤
          (bs.length : ℝ) * (6001 / 6000) * |t₁ - t₂| := by
      intro bs hbs hKbs
      induction bs with
      | nil => simp
      | cons b rest ih =>
        have hb := hbs b (List.mem_cons_self ..)
        have hKb := hKbs b (List.mem_cons_self ..)
        have hih := ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
          (fun b' hb' => hKbs b' (List.mem_cons_of_mem _ hb'))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hm1 : ((ZetaWindow.simpleBox b).multiplicity : ℝ) = 1 := by simp [ZetaWindow.simpleBox]
        rw [hm1, one_mul, one_mul]
        set γ : ℝ := boxMid (ZetaWindow.simpleBox b)
        have hclamp : boxClampedMid H (ZetaWindow.simpleBox b) = γ := by
          unfold boxClampedMid; dsimp only [H, γ]
          rw [min_eq_right (by push_cast; linarith), max_eq_right (by linarith)]
        rw [hclamp]
        have hterm : |(Complex.exp (((γ * t₁ : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re -
              (Complex.exp (((γ * t₂ : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re| ≤
            (6001 / 6000) * |t₁ - t₂| := by
          rw [← Complex.sub_re, ← sub_mul]
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul]
          have hexp_lip : ‖Complex.exp (((γ * t₁ : ℝ) : ℂ) * I) - Complex.exp (((γ * t₂ : ℝ) : ℂ) * I)‖ ≤
              |γ * t₁ - γ * t₂| := by
            have hderiv : ∀ r : ℝ, HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * I))
                (Complex.exp ((r : ℂ) * I) * I) r := fun r => by
              have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
              exact (Complex.hasDerivAt_exp _).comp r (by simpa using hof.mul_const I)
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
              ((by fun_prop : Continuous fun r : ℝ => Complex.exp ((r : ℂ) * I) * I).intervalIntegrable (γ * t₂) (γ * t₁))
            rw [← hftc]
            have hle := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun r : ℝ => Complex.exp ((r : ℂ) * I) * I) (C := 1) (a := γ * t₂) (b := γ * t₁)
              fun r _ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
            simpa [one_mul, abs_sub_comm] using hle
          rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < γ)] at hexp_lip
          calc ‖Complex.exp (((γ * t₁ : ℝ) : ℂ) * I) - Complex.exp (((γ * t₂ : ℝ) : ℂ) * I)‖ *
                ‖K ((1 / 2 : ℂ) + (γ : ℂ) * I)‖
              ≤ (γ * |t₁ - t₂|) * ‖K ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ :=
                mul_le_mul_of_nonneg_right hexp_lip (norm_nonneg _)
            _ = (γ * ‖K ((1 / 2 : ℂ) + (γ : ℂ) * I)‖) * |t₁ - t₂| := by ring
            _ ≤ (6001 / 6000) * |t₁ - t₂| := mul_le_mul_of_nonneg_right hKb (abs_nonneg _)
        calc |(Complex.exp (((γ * t₁ : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re + _ -
              ((Complex.exp (((γ * t₂ : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re + _)|
            = |((Complex.exp (((γ * t₁ : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re -
                (Complex.exp (((γ * t₂ : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re) + _| := by
              congr 1; ring
          _ ≤ |_| + |_| := abs_add_le _ _
          _ ≤ (6001 / 6000) * |t₁ - t₂| + (rest.length : ℝ) * (6001 / 6000) * |t₁ - t₂| := add_le_add hterm hih
          _ = ((rest.length : ℝ) + 1) * (6001 / 6000) * |t₁ - t₂| := by ring
    have h1 := hsum active300 h55 hK
    have hlen : (active300.length : ℝ) ≤ 300 := by exact_mod_cast List.length_take_le 300 brackets800
    have h2 : 2 * ((active300.length : ℝ) * (6001 / 6000) * |t₁ - t₂|) ≤ (6001 / 10 : ℝ) * |t₁ - t₂| := by
      have : 2 * ((active300.length : ℝ) * (6001 / 6000)) ≤ 6001 / 10 := by linarith
      nlinarith [abs_nonneg (t₁ - t₂)]
    linarith
  have hKbound : ∀ b ∈ active300,
      boxMid (ZetaWindow.simpleBox b) * ‖gvKM_pos σ H ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 6001 / 6000 ∧
      boxMid (ZetaWindow.simpleBox b) * ‖gvKm_pos σ H ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 6001 / 6000 := by
    intro b hb
    have ⟨hlo, hhi⟩ := h55 b hb
    set γ : ℝ := boxMid (ZetaWindow.simpleBox b)
    set s : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
    have hs_ge : γ ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s
      have him : s.im = γ := by simp [s]
      rw [him, abs_of_pos (by linarith)] at this; exact this
    have hs_ne : s ≠ 0 := norm_pos_iff.mp (by linarith)
    have hs_leH : ‖s‖ ≤ H / 50 := by
      have hreim := Complex.norm_le_abs_re_add_abs_im s
      have hre : s.re = 1 / 2 := by simp [s]
      have him : s.im = γ := by simp [s]
      rw [hre, him, abs_of_pos (by norm_num), abs_of_pos (by linarith)] at hreim
      dsimp only [H]; push_cast; linarith
    have ⟨hM, hm⟩ := norm_gvK_pos_sub_inv_le hσ0 hσ2 (by dsimp only [H]; norm_num) hs_ne hs_leH
    have h1s : ‖(1 : ℂ) / s‖ ≤ 1 / γ := by
      rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by linarith) hs_ge
    have hMn : ‖gvKM_pos σ H s‖ ≤ 1 / γ + 55 / H := by
      have := norm_sub_norm_le (gvKM_pos σ H s) (1 / s); linarith
    have hmn : ‖gvKm_pos σ H s‖ ≤ 1 / γ + 63 / H := by
      have := norm_sub_norm_le (gvKm_pos σ H s) (1 / s); linarith
    have hγH : γ * (63 / H) ≤ 1 / 6000 := by
      dsimp only [H]; push_cast; rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    constructor
    · calc γ * ‖gvKM_pos σ H s‖ ≤ γ * (1 / γ + 55 / H) := mul_le_mul_of_nonneg_left hMn (by linarith)
        _ = 1 + γ * (55 / H) := by field_simp [(by linarith : γ ≠ 0)]
        _ ≤ 6001 / 6000 := by
            have : γ * (55 / H) ≤ γ * (63 / H) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) (by dsimp only [H]; positivity)) (by linarith)
            linarith
    · calc γ * ‖gvKm_pos σ H s‖ ≤ γ * (1 / γ + 63 / H) := mul_le_mul_of_nonneg_left hmn (by linarith)
        _ = 1 + γ * (63 / H) := by field_simp [(by linarith : γ ≠ 0)]
        _ ≤ 6001 / 6000 := by linarith
  constructor
  · rw [show -gvBoxSumM σ H (Real.exp t₁) (active300.map ZetaWindow.simpleBox) -
        (-gvBoxSumM σ H (Real.exp t₂) (active300.map ZetaWindow.simpleBox)) =
        -(gvBoxSumM σ H (Real.exp t₁) (active300.map ZetaWindow.simpleBox) -
          gvBoxSumM σ H (Real.exp t₂) (active300.map ZetaWindow.simpleBox)) by ring, abs_neg]
    simpa only [gvBoxSumM, gvBoxTermM, Real.log_exp] using hgen (gvKM_pos σ H) (fun b hb => (hKbound b hb).1)
  · simpa only [gvBoxSumm, gvBoxTermm, Real.log_exp] using hgen (gvKm_pos σ H) (fun b hb => (hKbound b hb).2)

private lemma dotRe_gv_approx {σ t eps : ℝ} {bs : List Bracket} {rots cMs cms : List (ℕ × ℕ)}
    (hlen : bs.length ≤ 300) (heps : eps ≤ 100 / Q30R')
    (hrot : List.Forall₂ (fun b z =>
      ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * t : ℝ) : ℂ) * I)‖ ≤ eps) bs rots)
    (hM : List.Forall₂ (GVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) bs cMs)
    (hm : List.Forall₂ (GVCoeffApproxm σ ((31500000000 : ℕ) : ℝ)) bs cms) :
    let H : ℝ := (31500000000 : ℕ)
    let vM := dotReAux rots cMs 0 0
    let vm := dotReAux rots cms 0 0
    |((vM.1 : ℝ) - (vM.2 : ℝ)) / (2 : ℝ) ^ 59 -
      (-gvBoxSumM σ H (Real.exp t) (bs.map ZetaWindow.simpleBox))| ≤ 1 / 2000 ∧
    |((vm.1 : ℝ) - (vm.2 : ℝ)) / (2 : ℝ) ^ 59 -
      gvBoxSumm σ H (Real.exp t) (bs.map ZetaWindow.simpleBox)| ≤ 1 / 2000 := by
  intro H vM vm
  have hgen : ∀ (cs : List (ℕ × ℕ)) (K : ℂ → ℂ)
      (hC : List.Forall₂ (fun b z => 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧
        boxMid (ZetaWindow.simpleBox b) ≤ 601 ∧ ‖b30CC z‖ ≤ 1 ∧
        ‖b30CC z - K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 530 / Q30R') bs cs),
      |(((dotReAux rots cs 0 0).1 : ℝ) - ((dotReAux rots cs 0 0).2 : ℝ)) / (2 : ℝ) ^ 59 -
        2 * ((bs.map ZetaWindow.simpleBox).map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum| ≤ 1 / 2000 := by
    intro cs K hC
    have hlen_rc : rots.length = cs.length := hrot.length_eq.symm.trans hC.length_eq
    have hex := dotReAux_exact rots cs 0 0 hlen_rc
    dsimp only at hex
    simp only [Nat.cast_zero, sub_zero, zero_add] at hex
    have hdiv : (((dotReAux rots cs 0 0).1 : ℝ) - ((dotReAux rots cs 0 0).2 : ℝ)) / (2 : ℝ) ^ 59 =
        2 * (List.zipWith (fun z c => (b30RC z * b30CC c).re) rots cs).sum := by
      rw [hex]; ring
    rw [hdiv, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : ∀ (bs' : List Bracket) (rs' cs' : List (ℕ × ℕ)),
        List.Forall₂ (fun b z =>
          ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * t : ℝ) : ℂ) * I)‖ ≤ eps) bs' rs' →
        List.Forall₂ (fun b z => 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧
          boxMid (ZetaWindow.simpleBox b) ≤ 601 ∧ ‖b30CC z‖ ≤ 1 ∧
          ‖b30CC z - K ((1 / 2 : ℂ) + (boxMid (ZetaWindow.simpleBox b) : ℂ) * I)‖ ≤ 530 / Q30R') bs' cs' →
        |(List.zipWith (fun z c => (b30RC z * b30CC c).re) rs' cs').sum -
          ((bs'.map ZetaWindow.simpleBox).map fun b => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum| ≤
          (bs'.length : ℝ) * (eps + 530 / Q30R') := by
      intro bs' rs' cs' hr hc
      induction hr generalizing cs' with
      | nil => cases hc; simp
      | @cons b z bs1 rs1 hbz hrest ih =>
        cases hc with
        | @cons _ c _ cs1 hbc hcrest =>
          have hih := ih cs1 hcrest
          simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
            Nat.cast_add, Nat.cast_one]
          set γ : ℝ := boxMid (ZetaWindow.simpleBox b)
          have hm1 : ((ZetaWindow.simpleBox b).multiplicity : ℝ) = 1 := by simp [ZetaWindow.simpleBox]
          have hclamp : boxClampedMid H (ZetaWindow.simpleBox b) = γ := by
            unfold boxClampedMid; dsimp only [H, γ]
            rw [min_eq_right (by push_cast; linarith [hbc.2.1]), max_eq_right (by linarith [hbc.1])]
          rw [hm1, one_mul, hclamp]
          have hhead : |(b30RC z * b30CC c).re -
                (Complex.exp (((γ * t : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re| ≤
              eps + 530 / Q30R' := by
            rw [← Complex.sub_re]
            refine (Complex.abs_re_le_norm _).trans ?_
            have hsp : b30RC z * b30CC c - Complex.exp (((γ * t : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I) =
                (b30RC z - Complex.exp (((γ * t : ℝ) : ℂ) * I)) * b30CC c +
                Complex.exp (((γ * t : ℝ) : ℂ) * I) * (b30CC c - K ((1 / 2 : ℂ) + (γ : ℂ) * I)) := by ring
            rw [hsp]
            calc ‖_‖ ≤ ‖b30RC z - Complex.exp (((γ * t : ℝ) : ℂ) * I)‖ * ‖b30CC c‖ +
                  ‖Complex.exp (((γ * t : ℝ) : ℂ) * I)‖ * ‖b30CC c - K ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ :=
                    (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
              _ ≤ eps * 1 + 1 * (530 / Q30R') := by
                  rw [Complex.norm_exp_ofReal_mul_I]
                  exact add_le_add (mul_le_mul hbz hbc.2.2.1 (norm_nonneg _) (le_trans (norm_nonneg _) hbz))
                    (mul_le_mul_of_nonneg_left hbc.2.2.2 (by norm_num))
              _ = eps + 530 / Q30R' := by ring
          calc |(b30RC z * b30CC c).re + _ - ((Complex.exp (((γ * t : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re + _)|
              = |((b30RC z * b30CC c).re - (Complex.exp (((γ * t : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re) + _| := by
                congr 1; ring
            _ ≤ |_| + |_| := abs_add_le _ _
            _ ≤ (eps + 530 / Q30R') + (bs1.length : ℝ) * (eps + 530 / Q30R') := add_le_add hhead hih
            _ = ((bs1.length : ℝ) + 1) * (eps + 530 / Q30R') := by ring
    have hbound := hsum bs rots cs hrot hC
    have hlenR : (bs.length : ℝ) ≤ 300 := by exact_mod_cast hlen
    have hterm_le : eps + 530 / Q30R' ≤ 630 / Q30R' := by linarith
    have hmul : (bs.length : ℝ) * (eps + 530 / Q30R') ≤ 300 * (630 / Q30R') := by
      cases hrot with
      | nil => simp; unfold Q30R'; positivity
      | cons h1 _ =>
        have hnn : 0 ≤ eps + 530 / Q30R' := by
          have : 0 ≤ eps := le_trans (norm_nonneg _) h1
          unfold Q30R'; positivity
        exact mul_le_mul hlenR hterm_le hnn (by norm_num)
    have hnum : 2 * (300 * (630 / Q30R')) ≤ 1 / 2000 := by unfold Q30R'; norm_num
    linarith
  constructor
  · have h1 := hgen cMs (fun s => -gvKM_pos σ H s) hM
    have hneg_sum : -gvBoxSumM σ H (Real.exp t) (bs.map ZetaWindow.simpleBox) =
        2 * ((bs.map ZetaWindow.simpleBox).map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
            (-gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I))).re).sum := by
      unfold gvBoxSumM gvBoxTermM
      rw [Real.log_exp]
      have hneg_list : ∀ L : List Buthe.ZeroBox,
          -(L.map fun b => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
              gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)).re).sum =
          (L.map fun b => (b.multiplicity : ℝ) *
            (Complex.exp (((boxClampedMid H b * t : ℝ) : ℂ) * I) *
              (-gvKM_pos σ H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I))).re).sum := by
        intro L; induction L with
        | nil => simp
        | cons b rest ih =>
          simp only [List.map_cons, List.sum_cons, mul_neg, Complex.neg_re] at ih ⊢; linarith
      rw [← mul_neg, hneg_list]
    rw [hneg_sum]; exact h1
  · simpa only [gvBoxSumm, gvBoxTermm, Real.log_exp] using hgen cms (gvKm_pos σ H) hm

private lemma checkGVLeafValues_sound {cMs cms rots : List (ℕ × ℕ)} {d aIdx : ℕ} {eps : ℝ}
    (heps : eps ≤ 100 / Q30R')
    (hLeaf : checkGVLeafValues GV_LIP_BASE_Q30 GV_LIM_Q30 d (dotReAux rots cMs 0 0, dotReAux rots cms 0 0) = true)
    (hrot : List.Forall₂ (fun b z =>
      ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * gvDyadicMid d aIdx : ℝ) : ℂ) * I)‖ ≤ eps)
      active300 rots)
    (hM_all : ∀ σ : ℝ, 0 < σ → σ ≤ 2 → List.Forall₂ (GVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) active300 cMs)
    (hm_all : ∀ σ : ℝ, 0 < σ → σ ≤ 2 → List.Forall₂ (GVCoeffApproxm σ ((31500000000 : ℕ) : ℝ)) active300 cms) :
    ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      gvDyadicA d aIdx ≤ Real.log x → Real.log x ≤ gvDyadicA d (aIdx + 1) →
      let σ := 1 + 1 / Real.log x;
      (-gvBoxSumM σ ((31500000000 : ℕ) : ℝ) x (active300.map ZetaWindow.simpleBox) ≤ 761 / 1000 ∧
       gvBoxSumm σ ((31500000000 : ℕ) : ℝ) x (active300.map ZetaWindow.simpleBox) ≤ 761 / 1000) := by
  intro x hxLo hxHi hlogLo hlogHi σ
  have hxPos : 0 < x := by norm_num at hxLo; linarith
  have hlog_ge1 : 1 < Real.log x := by
    have h41 : (41 : ℝ) ≤ Real.log x :=
      (by norm_num : (41 : ℝ) ≤ 5305 / 128).trans
        (gv_tLo_le_log_1e18.trans (Real.log_le_log (by positivity) hxLo.le))
    linarith
  have hσ0 : 0 < σ := by dsimp only [σ]; positivity
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]
    have : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr hlog_ge1.le
    linarith
  have hM := hM_all σ hσ0 hσ2
  have hm := hm_all σ hσ0 hσ2
  have h55 : ∀ b ∈ active300, 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601 := by
    have hgen : ∀ {bs cs}, List.Forall₂ (GVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) bs cs →
        ∀ b ∈ bs, 14 ≤ boxMid (ZetaWindow.simpleBox b) ∧ boxMid (ZetaWindow.simpleBox b) ≤ 601 := by
      intro bs cs h; induction h with
      | nil => intro _ hb; cases hb
      | @cons b0 _ _ _ h0 _ ih =>
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨h0.1, h0.2.1⟩
        · exact ih b hb'
    exact hgen hM
  have hlen300 : active300.length ≤ 300 := List.length_take_le 300 brackets800
  have ⟨hdotM, hdotm⟩ := dotRe_gv_approx hlen300 heps hrot hM hm
  have ⟨hlipM, hlipm⟩ := gvBoxSum_lip_active300 (t₁ := Real.log x) (t₂ := gvDyadicMid d aIdx) hσ0 hσ2 h55
  rw [Real.exp_log hxPos] at hlipM hlipm
  have hhalf : |Real.log x - gvDyadicMid d aIdx| ≤ 37 / (32 * (2 : ℝ) ^ d) := by
    have hhi_eq : gvDyadicA d (aIdx + 1) = gvDyadicMid d aIdx + 37 / (32 * (2 : ℝ) ^ d) := by
      unfold gvDyadicMid gvDyadicA; push_cast; ring
    have hlo_eq : gvDyadicA d aIdx = gvDyadicMid d aIdx - 37 / (32 * (2 : ℝ) ^ d) := by
      unfold gvDyadicMid gvDyadicA; ring
    rw [abs_le]; constructor <;> linarith only [hlogLo, hlogHi, hhi_eq, hlo_eq]
  have hQpos : (0 : ℝ) < Q30R' := by unfold Q30R'; positivity
  have hlip_nat : (6001 / 10 : ℝ) * (37 / (32 * (2 : ℝ) ^ d)) ≤
      ((Nat.add (Nat.shiftRight GV_LIP_BASE_Q30 d) 4 : ℕ) : ℝ) / Q30R' := by
    have h2 := (nat_shiftRight_bounds GV_LIP_BASE_Q30 d).2
    have hdiv := div_le_div_of_nonneg_right h2.le hQpos.le
    have hL : (GV_LIP_BASE_Q30 : ℝ) / ((2 ^ d : ℕ) : ℝ) / Q30R' = 694 / (2 : ℝ) ^ d := by
      unfold GV_LIP_BASE_Q30 Q30N Q30R'; rw [nat_mul_eq]; push_cast; ring
    have hR : (((Nat.shiftRight GV_LIP_BASE_Q30 d : ℕ) : ℝ) + 1) / Q30R' ≤
        ((Nat.add (Nat.shiftRight GV_LIP_BASE_Q30 d) 4 : ℕ) : ℝ) / Q30R' := by
      refine div_le_div_of_nonneg_right ?_ hQpos.le
      rw [nat_add_eq]; push_cast; linarith
    have h694 : (6001 / 10 : ℝ) * (37 / (32 * (2 : ℝ) ^ d)) ≤ 694 / (2 : ℝ) ^ d := by
      have hrew : (6001 / 10 : ℝ) * (37 / (32 * (2 : ℝ) ^ d)) = (222037 / 320 : ℝ) / (2 : ℝ) ^ d := by ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [hL] at hdiv
    exact h694.trans (hdiv.trans hR)
  unfold checkGVLeafValues at hLeaf
  simp only [Bool.and_eq_true, Nat.ble_eq] at hLeaf
  obtain ⟨hUp_ok, hDn_ok⟩ := hLeaf
  have hlim_le : (GV_LIM_Q30 : ℝ) / Q30R' + 1 / 2000 ≤ 761 / 1000 := by
    unfold GV_LIM_Q30 Q30R'; norm_num
  have hval_le : ∀ (pP pN : ℕ),
      ((pP : ℝ) - (pN : ℝ)) / (2 : ℝ) ^ 59 ≤
        ((if Nat.ble pN pP then Nat.add (Nat.shiftRight (Nat.sub pP pN) 29) 1 else 0 : ℕ) : ℝ) / Q30R' := by
    intro pP pN
    by_cases hp : pN ≤ pP
    · have hb : Nat.ble pN pP = true := Nat.ble_eq.mpr hp
      simp only [hb, ↓reduceIte]
      have h2 := (nat_shiftRight_bounds (pP - pN) 29).2
      rw [Nat.cast_sub hp] at h2
      have hdiv := div_le_div_of_nonneg_right h2.le hQpos.le
      have hL : (((pP : ℝ) - (pN : ℝ)) / ((2 ^ 29 : ℕ) : ℝ)) / Q30R' = ((pP : ℝ) - (pN : ℝ)) / (2 : ℝ) ^ 59 := by
        unfold Q30R'; push_cast; ring
      have hR : (((Nat.shiftRight (pP - pN) 29 : ℕ) : ℝ) + 1) / Q30R' =
          ((Nat.add (Nat.shiftRight (Nat.sub pP pN) 29) 1 : ℕ) : ℝ) / Q30R' := by
        rw [nat_add_eq, nat_sub_eq]; push_cast; rfl
      rw [hL, hR] at hdiv; exact hdiv
    · have hb : Nat.ble pN pP = false := Bool.eq_false_iff.mpr fun ht => hp (Nat.ble_eq.mp ht)
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
      have hlt : (pP : ℝ) ≤ (pN : ℝ) := by exact_mod_cast (show pP ≤ pN by omega)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  set lipPad := Nat.add (Nat.shiftRight GV_LIP_BASE_Q30 d) 4
  set pP := (dotReAux rots cMs 0 0).1
  set pN := (dotReAux rots cMs 0 0).2
  set mP := (dotReAux rots cms 0 0).1
  set mN := (dotReAux rots cms 0 0).2
  have hUpR : ((if Nat.ble pN pP then Nat.add (Nat.shiftRight (Nat.sub pP pN) 29) 1 else 0 : ℕ) : ℝ) / Q30R' +
      (lipPad : ℝ) / Q30R' ≤ (GV_LIM_Q30 : ℝ) / Q30R' := by
    have h1 : (((if Nat.ble pN pP then Nat.add (Nat.shiftRight (Nat.sub pP pN) 29) 1 else 0 : ℕ) : ℝ) +
        (lipPad : ℝ)) ≤ (GV_LIM_Q30 : ℝ) := by
      have : Nat.add (if Nat.ble pN pP then Nat.add (Nat.shiftRight (Nat.sub pP pN) 29) 1 else 0) lipPad ≤ GV_LIM_Q30 := by
        simpa only [Nat.ble_eq] using hUp_ok
      rw [nat_add_eq] at this; exact_mod_cast this
    have := div_le_div_of_nonneg_right h1 hQpos.le
    rw [add_div] at this; exact this
  have hDnR : ((if Nat.ble mN mP then Nat.add (Nat.shiftRight (Nat.sub mP mN) 29) 1 else 0 : ℕ) : ℝ) / Q30R' +
      (lipPad : ℝ) / Q30R' ≤ (GV_LIM_Q30 : ℝ) / Q30R' := by
    have h1 : (((if Nat.ble mN mP then Nat.add (Nat.shiftRight (Nat.sub mP mN) 29) 1 else 0 : ℕ) : ℝ) +
        (lipPad : ℝ)) ≤ (GV_LIM_Q30 : ℝ) := by
      have : Nat.add (if Nat.ble mN mP then Nat.add (Nat.shiftRight (Nat.sub mP mN) 29) 1 else 0) lipPad ≤ GV_LIM_Q30 := by
        simpa only [Nat.ble_eq] using hDn_ok
      rw [nat_add_eq] at this; exact_mod_cast this
    have := div_le_div_of_nonneg_right h1 hQpos.le
    rw [add_div] at this; exact this
  have hlip_mul : (6001 / 10 : ℝ) * |Real.log x - gvDyadicMid d aIdx| ≤ (lipPad : ℝ) / Q30R' :=
    (mul_le_mul_of_nonneg_left hhalf (by norm_num)).trans hlip_nat
  constructor
  · have h1 := (abs_le.mp hlipM).2
    have h2 := (abs_le.mp hdotM).1
    have h3 := hval_le pP pN
    linarith
  · have h1 := (abs_le.mp hlipm).2
    have h2 := (abs_le.mp hdotm).1
    have h3 := hval_le mP mN
    linarith

private lemma checkGVDyadicScalar_sound {cMs cms : List (ℕ × ℕ)}
    (hM_all : ∀ σ : ℝ, 0 < σ → σ ≤ 2 → List.Forall₂ (GVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) active300 cMs)
    (hm_all : ∀ σ : ℝ, 0 < σ → σ ≤ 2 → List.Forall₂ (GVCoeffApproxm σ ((31500000000 : ℕ) : ℝ)) active300 cms) :
    ∀ (steps : List (List (ℕ × ℕ))) (d aIdx : ℕ) (rots : List (ℕ × ℕ)) (eps : ℝ),
      eps + (steps.length : ℝ) * (8 / Q30R') ≤ 100 / Q30R' →
      (∀ (j : ℕ) (hj : j < steps.length),
        List.Forall₂ (fun b w =>
          ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
            (37 / (64 * (2 : ℝ) ^ (d + j))) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
          active300 (steps.get ⟨j, hj⟩)) →
      List.Forall₂ (fun b z =>
        ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * gvDyadicMid d aIdx : ℝ) : ℂ) * I)‖ ≤ eps)
        active300 rots →
      checkGVDyadicScalar cMs cms GV_LIP_BASE_Q30 GV_LIM_Q30 steps d rots = true →
      ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
        gvDyadicA d aIdx ≤ Real.log x → Real.log x ≤ gvDyadicA d (aIdx + 1) →
        let σ := 1 + 1 / Real.log x;
        (-gvBoxSumM σ ((31500000000 : ℕ) : ℝ) x (active300.map ZetaWindow.simpleBox) ≤ 761 / 1000 ∧
         gvBoxSumm σ ((31500000000 : ℕ) : ℝ) x (active300.map ZetaWindow.simpleBox) ≤ 761 / 1000) := by
  intro steps
  induction steps with
  | nil =>
    intro d aIdx rots eps heps _ hrot hok
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero] at heps
    simp only [checkGVDyadicScalar] at hok
    exact checkGVLeafValues_sound heps hok hrot hM_all hm_all
  | cons st rest ih =>
    intro d aIdx rots eps heps hsteps hrot hok x hxLo hxHi hlogLo hlogHi
    simp only [checkGVDyadicScalar] at hok
    by_cases hlf : checkGVLeafValues GV_LIP_BASE_Q30 GV_LIM_Q30 d (dotReAux rots cMs 0 0, dotReAux rots cms 0 0) = true
    · have heps' : eps ≤ 100 / Q30R' := by
        have : (0 : ℝ) ≤ ((st :: rest).length : ℝ) * (8 / Q30R') := by unfold Q30R'; positivity
        linarith
      exact checkGVLeafValues_sound heps' hlf hrot hM_all hm_all x hxLo hxHi hlogLo hlogHi
    · simp only [hlf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      have hst : List.Forall₂ (fun b w =>
          ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
            (37 / (64 * (2 : ℝ) ^ d)) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R') active300 st := by
        simpa using hsteps 0 (Nat.zero_lt_succ _)
      have hrest : ∀ (j : ℕ) (hj : j < rest.length),
          List.Forall₂ (fun b w =>
            ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
              (37 / (64 * (2 : ℝ) ^ (d + 1 + j))) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
            active300 (rest.get ⟨j, hj⟩) := by
        intro j hj
        have h := hsteps (j + 1) (Nat.succ_lt_succ hj)
        simpa only [List.get_cons_succ, show d + (j + 1) = d + 1 + j by omega] using h
      have heps_next : (eps + 8 / Q30R') + (rest.length : ℝ) * (8 / Q30R') ≤ 100 / Q30R' := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at heps; linarith
      have heps_small : eps ≤ 1 / 100 := by
        have h1 : eps ≤ 100 / Q30R' := by
          have : (0 : ℝ) ≤ ((st :: rest).length : ℝ) * (8 / Q30R') := by unfold Q30R'; positivity
          linarith
        have h2 : 100 / Q30R' ≤ 1 / 100 := by unfold Q30R'; norm_num
        linarith
      have hMulL : List.Forall₂ (fun b z =>
          ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * gvDyadicMid (d + 1) (2 * aIdx) : ℝ) : ℂ) * I)‖ ≤
            eps + 8 / Q30R') active300 (mulRotorsL rots st) := by
        have hgen : ∀ (bs : List Bracket) (rs ws : List (ℕ × ℕ)),
            List.Forall₂ (fun b z => ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * gvDyadicMid d aIdx : ℝ) : ℂ) * I)‖ ≤ eps) bs rs →
            List.Forall₂ (fun b w => ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * (37 / (64 * (2 : ℝ) ^ d)) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R') bs ws →
            List.Forall₂ (fun b z => ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * gvDyadicMid (d + 1) (2 * aIdx) : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R') bs (mulRotorsL rs ws) := by
          intro bs rs ws hr hw
          induction hr generalizing ws with
          | nil => cases hw; simp [mulRotorsL]
          | @cons b z bs1 rs1 hbz hr1 ih1 =>
            cases hw with
            | @cons _ w _ ws1 hbw hw1 =>
              refine List.Forall₂.cons ?_ (ih1 ws1 hw1)
              rw [gvDyadicMid_left, mul_sub]
              exact rotMulL_sound heps_small hbz hbw
        exact hgen active300 rots st hrot hst
      have hMulR : List.Forall₂ (fun b z =>
          ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * gvDyadicMid (d + 1) (2 * aIdx + 1) : ℝ) : ℂ) * I)‖ ≤
            eps + 8 / Q30R') active300 (mulRotorsR rots st) := by
        have hgen : ∀ (bs : List Bracket) (rs ws : List (ℕ × ℕ)),
            List.Forall₂ (fun b z => ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * gvDyadicMid d aIdx : ℝ) : ℂ) * I)‖ ≤ eps) bs rs →
            List.Forall₂ (fun b w => ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * (37 / (64 * (2 : ℝ) ^ d)) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R') bs ws →
            List.Forall₂ (fun b z => ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * gvDyadicMid (d + 1) (2 * aIdx + 1) : ℝ) : ℂ) * I)‖ ≤ eps + 8 / Q30R') bs (mulRotorsR rs ws) := by
          intro bs rs ws hr hw
          induction hr generalizing ws with
          | nil => cases hw; simp [mulRotorsR]
          | @cons b z bs1 rs1 hbz hr1 ih1 =>
            cases hw with
            | @cons _ w _ ws1 hbw hw1 =>
              refine List.Forall₂.cons ?_ (ih1 ws1 hw1)
              rw [gvDyadicMid_right, mul_add]
              exact rotMulR_sound heps_small hbz hbw
        exact hgen active300 rots st hrot hst
      rcases le_or_gt (Real.log x) (gvDyadicMid d aIdx) with hle | hgt
      · refine ih (d + 1) (2 * aIdx) (mulRotorsL rots st) (eps + 8 / Q30R') heps_next hrest hMulL
          (by simpa only [nat_add_eq] using hok.1) x hxLo hxHi ?_ ?_
        · rw [gvDyadicA_double]; exact hlogLo
        · rw [gvDyadicA_mid]; exact hle
      · refine ih (d + 1) (2 * aIdx + 1) (mulRotorsR rots st) (eps + 8 / Q30R') heps_next hrest hMulR
          (by simpa only [nat_add_eq] using hok.2) x hxLo hxHi ?_ ?_
        · rw [gvDyadicA_mid]; exact hgt.le
        · rw [show 2 * aIdx + 1 + 1 = 2 * aIdx + 2 by omega, gvDyadicA_double_succ]; exact hlogHi

private lemma map_cn48ToB30_approx_gv {bs : List Bracket} {t96 : ℕ} {tR : ℝ}
    (ht_eq : (t96 : ℝ) / Q96R = tR) (ht_le : tR ≤ 45)
    (hbs : ∀ b ∈ bs, boxMid (ZetaWindow.simpleBox b) ≤ 601) :
    List.Forall₂ (fun b z =>
      ‖b30RC z - Complex.exp (((boxMid (ZetaWindow.simpleBox b) * tR : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
      bs (bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) t96) 96))) := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    refine List.Forall₂.cons ?_ (ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
    have hb601 : boxMid (ZetaWindow.simpleBox b) ≤ 601 := hbs b (List.mem_cons_self ..)
    set x96 := Nat.shiftRight (Nat.mul (gamma96 b) t96) 96
    have ⟨hs1, hs2⟩ := nat_shiftRight_bounds (gamma96 b * t96) 96
    have hcast96 : ((2 ^ 96 : ℕ) : ℝ) = Q96R := by unfold Q96R; rfl
    rw [hcast96] at hs1 hs2
    have hprod_eq : ((gamma96 b * t96 : ℕ) : ℝ) / Q96R / Q96R = boxMid (ZetaWindow.simpleBox b) * tR := by
      rw [← gamma96_val b, ← ht_eq]; push_cast; ring
    have hang_err : |(x96 : ℝ) / Q96R - boxMid (ZetaWindow.simpleBox b) * tR| ≤ 1 / Q96R := by
      rw [← hprod_eq, ← sub_div, abs_div, abs_of_pos Q96R_pos]
      have : |((x96 : ℕ) : ℝ) - ((gamma96 b * t96 : ℕ) : ℝ) / Q96R| ≤ 1 := by
        dsimp only [x96]; rw [nat_mul_eq, abs_le]; constructor <;> linarith
      exact div_le_div_of_nonneg_right this Q96R_pos.le
    have hx96_le : x96 ≤ 2 ^ 140 := by
      have h1 : ((x96 : ℕ) : ℝ) / Q96R ≤ boxMid (ZetaWindow.simpleBox b) * tR + 1 / Q96R := by
        linarith [(abs_le.mp hang_err).2]
      have h2 : boxMid (ZetaWindow.simpleBox b) * tR ≤ 601 * 45 := by
        have ht_nn : 0 ≤ tR := by rw [← ht_eq]; positivity
        have hγ_nn : 0 ≤ boxMid (ZetaWindow.simpleBox b) := by rw [boxMid_simpleBox]; positivity
        nlinarith
      have h3 : ((x96 : ℕ) : ℝ) ≤ (boxMid (ZetaWindow.simpleBox b) * tR + 1 / Q96R) * Q96R := by
        rwa [div_le_iff₀ Q96R_pos] at h1
      have hq : (1 / Q96R) * Q96R = 1 := by field_simp [Q96R_pos.ne']
      rw [add_mul, hq] at h3
      have h4 : (601 * 45 : ℝ) * Q96R + 1 ≤ ((2 ^ 140 : ℕ) : ℝ) := by unfold Q96R; push_cast; norm_num
      have hbig : ((x96 : ℕ) : ℝ) ≤ ((2 ^ 140 : ℕ) : ℝ) := by nlinarith only [h3, h2, h4, Q96R_pos]
      exact_mod_cast hbig
    have ⟨hc, hs⟩ := cn48ToB30_spec hx96_le
    have hc2 : |Real.cos ((x96 : ℝ) / Q96R) - Real.cos (boxMid (ZetaWindow.simpleBox b) * tR)| ≤ 1 / Q96R :=
      (Real.abs_cos_sub_cos_le _ _).trans hang_err
    have hs2' : |Real.sin ((x96 : ℝ) / Q96R) - Real.sin (boxMid (ZetaWindow.simpleBox b) * tR)| ≤ 1 / Q96R :=
      (Real.abs_sin_sub_sin_le _ _).trans hang_err
    have hq96 : 1 / Q96R ≤ 1 / (2 * Q30R') := by unfold Q96R Q30R'; norm_num
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnorm := Complex.norm_le_abs_re_add_abs_im
      (b30RC (cn48ToB30 (cosSinPos48 x96)) -
        ((Real.cos (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) +
         (Real.sin (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) * I))
    have hre1 : (b30RC (cn48ToB30 (cosSinPos48 x96)) -
        ((Real.cos (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) +
         (Real.sin (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) * I)).re =
        b30RVal (cn48ToB30 (cosSinPos48 x96)).1 - Real.cos (boxMid (ZetaWindow.simpleBox b) * tR) := by
      simp only [b30RC, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have him1 : (b30RC (cn48ToB30 (cosSinPos48 x96)) -
        ((Real.cos (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) +
         (Real.sin (boxMid (ZetaWindow.simpleBox b) * tR) : ℂ) * I)).im =
        b30RVal (cn48ToB30 (cosSinPos48 x96)).2 - Real.sin (boxMid (ZetaWindow.simpleBox b) * tR) := by
      simp only [b30RC, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre1, him1] at hnorm
    have t1 := abs_sub_le (b30RVal (cn48ToB30 (cosSinPos48 x96)).1) (Real.cos ((x96 : ℝ) / Q96R))
      (Real.cos (boxMid (ZetaWindow.simpleBox b) * tR))
    have t2 := abs_sub_le (b30RVal (cn48ToB30 (cosSinPos48 x96)).2) (Real.sin ((x96 : ℝ) / Q96R))
      (Real.sin (boxMid (ZetaWindow.simpleBox b) * tR))
    linarith only [hnorm, t1, t2, hc, hs, hc2, hs2', hq96]

private lemma gv_step_dw_eq (j : ℕ) (hj10 : j < 10) :
    ((Nat.shiftLeft 37 (Nat.sub 90 (Nat.add j 3)) : ℕ) : ℝ) / Q96R =
      37 / (64 * (2 : ℝ) ^ (3 + j)) := by
  rw [nat_shiftLeft_mul, nat_sub_eq, nat_add_eq]; unfold Q96R; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hexp : 90 - (j + 3) + (6 + (3 + j)) = 96 := by omega
  have hpow : (2 : ℝ) ^ (90 - (j + 3)) * (64 * (2 : ℝ) ^ (3 + j)) = (2 : ℝ) ^ 96 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add, ← pow_add, hexp]
  have hne1 : ((2 : ℝ) ^ 96) ≠ 0 := pow_ne_zero 96 (by norm_num)
  have hne2 : (64 * (2 : ℝ) ^ (3 + j)) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero (3 + j) (by norm_num))
  rw [div_eq_div_iff hne1 hne2]
  calc ((37 * 2 ^ (90 - (j + 3)) : ℕ) : ℝ) * (64 * (2 : ℝ) ^ (3 + j))
      = 37 * ((2 : ℝ) ^ (90 - (j + 3)) * (64 * (2 : ℝ) ^ (3 + j))) := by push_cast; ring
    _ = 37 * (2 : ℝ) ^ 96 := by rw [hpow]

private lemma checkGVSlice1e19Scalar_sound {k : ℕ} (hk : k < 8)
    (hok : checkGVSlice1e19Scalar k = true) :
    ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      gvDyadicA 3 k ≤ Real.log x → Real.log x ≤ gvDyadicA 3 (k + 1) →
      let σ := 1 + 1 / Real.log x;
      (-gvBoxSumM σ ((31500000000 : ℕ) : ℝ) x (active300.map ZetaWindow.simpleBox) ≤ 761 / 1000 ∧
       gvBoxSumm σ ((31500000000 : ℕ) : ℝ) x (active300.map ZetaWindow.simpleBox) ≤ 761 / 1000) := by
  have hM_all : ∀ σ : ℝ, 0 < σ → σ ≤ 2 →
      List.Forall₂ (GVCoeffApproxM σ ((31500000000 : ℕ) : ℝ)) active300 cGVM300 :=
    fun σ h0 h2 => (checkGVCoeffList_sound h0 h2 active300 cGVM300 cGVm300 gvCoeffs300_ok).1
  have hm_all : ∀ σ : ℝ, 0 < σ → σ ≤ 2 →
      List.Forall₂ (GVCoeffApproxm σ ((31500000000 : ℕ) : ℝ)) active300 cGVm300 :=
    fun σ h0 h2 => (checkGVCoeffList_sound h0 h2 active300 cGVM300 cGVm300 gvCoeffs300_ok).2
  have h601 : ∀ b ∈ active300, boxMid (ZetaWindow.simpleBox b) ≤ 601 := by
    have hM1 := hM_all 1 (by norm_num) (by norm_num)
    have hgen : ∀ {bs cs}, List.Forall₂ (GVCoeffApproxM 1 ((31500000000 : ℕ) : ℝ)) bs cs →
        ∀ b ∈ bs, boxMid (ZetaWindow.simpleBox b) ≤ 601 := by
      intro bs cs h; induction h with
      | nil => intro _ hb; cases hb
      | @cons b0 _ _ _ h0 _ ih =>
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact h0.2.1
        · exact ih b hb'
    exact hgen hM1
  unfold checkGVSlice1e19Scalar at hok
  set midNum := Nat.add 10610 (Nat.mul (Nat.add (Nat.mul 2 k) 1) 37)
  have hmid_eq : ((Nat.shiftLeft midNum 88 : ℕ) : ℝ) / Q96R = gvDyadicMid 3 k := by
    rw [nat_shiftLeft_mul]; dsimp only [midNum]; simp only [nat_add_eq, nat_mul_eq]
    unfold gvDyadicMid Q96R; push_cast; ring
  have hmid_le : gvDyadicMid 3 k ≤ 45 := by
    unfold gvDyadicMid
    have hkR : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hk
    linarith
  have hrot := map_cn48ToB30_approx_gv hmid_eq hmid_le h601
  have hsteps : ∀ (j : ℕ) (hj : j < (buildStepsGV1e19 active300).length),
      List.Forall₂ (fun b w =>
        ‖b30RC w - Complex.exp (((boxMid (ZetaWindow.simpleBox b) *
          (37 / (64 * (2 : ℝ) ^ (3 + j))) : ℝ) : ℂ) * I)‖ ≤ 5 / Q30R')
        active300 ((buildStepsGV1e19 active300).get ⟨j, hj⟩) := by
    intro j hj
    have hj10 : j < 10 := by simpa [buildStepsGV1e19] using hj
    have hget : (buildStepsGV1e19 active300).get ⟨j, hj⟩ = buildStepLevelGV1e19 active300 (Nat.add j 3) := by
      simp [buildStepsGV1e19]
    rw [hget]; unfold buildStepLevelGV1e19
    have hdw_eq := gv_step_dw_eq j hj10
    have hdw_le : 37 / (64 * (2 : ℝ) ^ (3 + j)) ≤ 45 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (3 + j) := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by positivity)]; linarith
    exact map_cn48ToB30_approx_gv hdw_eq hdw_le h601
  have heps : 5 / Q30R' + ((buildStepsGV1e19 active300).length : ℝ) * (8 / Q30R') ≤ 100 / Q30R' := by
    have hlen : (buildStepsGV1e19 active300).length = 10 := by simp [buildStepsGV1e19]
    rw [hlen]; norm_num
  exact checkGVDyadicScalar_sound hM_all hm_all (buildStepsGV1e19 active300) 3 k
    (initRotorsGV1e19 active300 k) (5 / Q30R') heps hsteps hrot hok

/-! ### 5. End-to-End `10¹⁸..10¹⁹` Certified Theorems (96-Bit Wide-Lane + OAI Family 384) -/

/-- **Certified `10¹⁸..10¹⁹` Graham–Vaaler Oscillatory Bound for the `300` Active Zeros of `Prefix1184`**:
    Directly lifts our `8,192`-leaf 96-bit wide-lane batched kernel (`gv_1e19_s0_ok .. gv_1e19_s7_ok`)
    and `gvCoeffs300_ok` to certify that for **EVERY real `x ∈ (10¹⁸, 10¹⁹]`**,
    `-gvBoxSumM (1 + 1/log x) 3.15e10 x active300 ≤ 761 / 1000` and
    `+gvBoxSumm (1 + 1/log x) 3.15e10 x active300 ≤ 761 / 1000`! -/
theorem gvActive300_1e18_1e19_H315e8_bound :
    ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x;
      (-gvBoxSumM σ ((31500000000 : ℕ) : ℝ) x (active300.map ZetaWindow.simpleBox) ≤ 761 / 1000 ∧
       gvBoxSumm σ ((31500000000 : ℕ) : ℝ) x (active300.map ZetaWindow.simpleBox) ≤ 761 / 1000) := by
  intro x hxLo hxHi
  have hlogLo : gvDyadicA 3 0 ≤ Real.log x := by
    unfold gvDyadicA; simp only [Nat.cast_zero, zero_mul, add_zero]
    exact gv_tLo_le_log_1e18.trans (Real.log_le_log (by positivity) hxLo.le)
  have hlogHi : Real.log x ≤ gvDyadicA 3 8 := by
    have h8 : gvDyadicA 3 8 = 5601 / 128 := by unfold gvDyadicA; norm_num
    rw [h8]
    exact (Real.log_le_log (by norm_num at hxLo; linarith) hxHi).trans log_1e19_le_gv_tHi
  rcases le_or_gt (Real.log x) (gvDyadicA 3 4) with h04 | h48
  · rcases le_or_gt (Real.log x) (gvDyadicA 3 2) with h02 | h24
    · rcases le_or_gt (Real.log x) (gvDyadicA 3 1) with h01 | h12
      · exact checkGVSlice1e19Scalar_sound (by omega) gv_1e19_s0_ok x hxLo hxHi hlogLo h01
      · exact checkGVSlice1e19Scalar_sound (by omega) gv_1e19_s1_ok x hxLo hxHi h12.le h02
    · rcases le_or_gt (Real.log x) (gvDyadicA 3 3) with h23 | h34
      · exact checkGVSlice1e19Scalar_sound (by omega) gv_1e19_s2_ok x hxLo hxHi h24.le h23
      · exact checkGVSlice1e19Scalar_sound (by omega) gv_1e19_s3_ok x hxLo hxHi h34.le h04
  · rcases le_or_gt (Real.log x) (gvDyadicA 3 6) with h46 | h68
    · rcases le_or_gt (Real.log x) (gvDyadicA 3 5) with h45 | h56
      · exact checkGVSlice1e19Scalar_sound (by omega) gv_1e19_s4_ok x hxLo hxHi h48.le h45
      · exact checkGVSlice1e19Scalar_sound (by omega) gv_1e19_s5_ok x hxLo hxHi h56.le h46
    · rcases le_or_gt (Real.log x) (gvDyadicA 3 7) with h67 | h78
      · exact checkGVSlice1e19Scalar_sound (by omega) gv_1e19_s6_ok x hxLo hxHi h68.le h67
      · exact checkGVSlice1e19Scalar_sound (by omega) gv_1e19_s7_ok x hxLo hxHi h78.le hlogHi

/-! ### 6. Grouped & Scaled Height-Band Midpoint Verification + Pointwise-Coupled Top-Decade Theorems

Fixes TWO critical obstructions discovered by external audit of the ungrouped / uniform-cap shortcut:
1. **Q30 Per-Row Rounding Wall**: `gvBoxWeightedErrQ30` adds `4` Q30 rounding units per row, so
   direct per-row Q30 checking rejects `> 5,368,709` rows (whereas `N(3.15e10) = 106,962,364,010`).
   Grouping raw rows into height bands `MidErrBand` replaces `107B` rows by `96` virtual summary
   boxes (`topBands96`, `384` divisions, `≤ 17,248,165 / 2^30 = 0.01606361 < 0.02`), and rescaling
   (`scalePair s`) supports Q80 (`s = 2^60`) with ZERO rounding of real zero coordinates!
2. **Pointwise Static+Oscillatory Coupling**: On `(10¹⁸, 10¹⁹]`, real full-table oscillation near
   `x ≈ 1.325e18` exceeds `0.7282` (making a uniform cap `≤ 0.60`/`0.62` unsatisfiable), while
   the actual local static shift there is only `~0.115` (`0.115 + 0.765 = 0.880 < 0.94`).
   Coupling `√x * (b_+(2π/H) - 1)` with `-gvBoxSumM` AT THE SAME `x` preserves full local headroom! -/

/-- A height-band grouping of raw rational zero boxes `(a, b) / den`.
    `virtualBox` is ONLY used as a monotonic upper bound for `gvMidErrConstWeighted`; real zero
    boxes `rows` are kept untouched for `ValidWideZeroList` and oscillatory summation! -/
structure MidErrBand where
  base : ℕ
  width : ℕ
  count : ℕ
  rows : List (ℕ × ℕ)

def MidErrBand.virtualBox (b : MidErrBand) : ℕ × ℕ :=
  (b.base, b.base + b.count * b.width)

def MidErrBand.Good (b : MidErrBand) (den : ℕ) : Prop :=
  den ≤ b.base ∧ b.rows.length ≤ b.count ∧
  ∀ p ∈ b.rows, b.base ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ≤ b.width

/-- Common integer rescaling of virtual-box endpoints so a Q20 band certificate (`den = 2^20`)
    automatically certifies Q80 (`s = 2^60`, `den' = 2^80`) or any finer denominator `2^20 * s`
    without rounding any genuine zero coordinate! -/
def scalePair (s : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * s, p.2 * s)

theorem wideBoxOfRat_scalePair {s : ℕ} (hs : 0 < s) (den : ℕ) (p : ℕ × ℕ) :
    wideBoxOfRat (den * s) (scalePair s p) = wideBoxOfRat den p := by
  have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [wideBoxOfRat, scalePair, Nat.cast_mul, mul_div_mul_right _ _ hsQ]

private lemma checkMidErrBandRowsAux_sound {base width : ℕ} :
    ∀ (rows : List (ℕ × ℕ)) (rem : ℕ),
      checkMidErrBandRowsAux base width rows rem = true →
      rows.length ≤ rem ∧ ∀ p ∈ rows, base ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ≤ width := by
  intro rows
  induction rows with
  | nil =>
    intro rem _
    exact ⟨Nat.zero_le rem, fun _ hp => absurd hp List.not_mem_nil⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro rem h
    cases rem with
    | zero => simp [checkMidErrBandRowsAux] at h
    | succ rem' =>
      simp only [checkMidErrBandRowsAux] at h
      split at h
      · rename_i hcond
        have ⟨hlen, hrest⟩ := ih rem' h
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq] at hcond
        refine ⟨Nat.succ_le_succ hlen, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
        · exact hrest q hq'
      · cases h

/-- Pure-`Nat` validator `checkMidErrBandRows` implies `MidErrBand.Good`. -/
theorem checkMidErrBandRows_sound {den : ℕ} {b : MidErrBand}
    (h : checkMidErrBandRows den b.base b.width b.count b.rows = true) :
    b.Good den := by
  unfold checkMidErrBandRows at h
  split at h
  · rename_i hbase
    have ⟨hlen, hrows⟩ := checkMidErrBandRowsAux_sound b.rows b.count h
    exact ⟨Nat.ble_eq.mp hbase, hlen, hrows⟩
  · cases h

private lemma gvBoxLipWeight_antitone {H T : ℝ} (hT : 0 ≤ T) {a b : Buthe.ZeroBox}
    (ha : (1 : ℝ) ≤ (a.lower : ℝ)) (hab : (a.lower : ℝ) ≤ (b.lower : ℝ)) :
    gvBoxLipWeight H T b ≤ gvBoxLipWeight H T a := by
  have hb : (1 : ℝ) ≤ (b.lower : ℝ) := ha.trans hab
  have ha0 : (0 : ℝ) < (a.lower : ℝ) := lt_of_lt_of_le zero_lt_one ha
  unfold gvBoxLipWeight
  simp only [ha, hb, ↓reduceIte]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hT) (add_le_add ?_ le_rfl)
  · exact div_le_div_of_nonneg_left (by norm_num) ha0 hab
  · exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ha0 2) (pow_le_pow_left₀ ha0.le hab 2)

private lemma two_mul_boxTerm_wideBoxOfRat {H T : ℝ} {den : ℕ} {p : ℕ × ℕ} (hp : p.1 ≤ p.2) :
    2 * (((wideBoxOfRat den p).multiplicity : ℝ) * boxHalfWidth (wideBoxOfRat den p) *
        gvBoxLipWeight H T (wideBoxOfRat den p)) =
      (((p.2 - p.1 : ℕ) : ℝ) / (den : ℝ)) * gvBoxLipWeight H T (wideBoxOfRat den p) := by
  unfold boxHalfWidth wideBoxOfRat
  rw [Nat.cast_sub hp]
  simp only [Nat.cast_one, one_mul]
  push_cast; ring

private lemma gvMidErrConstWeighted_sum_le {H T c : ℝ} {den : ℕ} (xs : List (ℕ × ℕ))
    (hc : ∀ p ∈ xs,
      2 * (((wideBoxOfRat den p).multiplicity : ℝ) * boxHalfWidth (wideBoxOfRat den p) *
        gvBoxLipWeight H T (wideBoxOfRat den p)) ≤ c) :
    gvMidErrConstWeighted H (xs.map (wideBoxOfRat den)) T ≤ (xs.length : ℝ) * c := by
  induction xs with
  | nil => simp [gvMidErrConstWeighted]
  | cons p ps ih =>
    have h1 := hc p (List.mem_cons_self ..)
    have h2 := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    simp only [gvMidErrConstWeighted, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at h2 ⊢
    linarith

theorem gvMidErrConstWeighted_band_le {H T : ℝ} {den : ℕ}
    (hden : 0 < den) (_hH : 0 < H) (hT : 0 ≤ T) {b : MidErrBand} (hgood : b.Good den) :
    gvMidErrConstWeighted H (b.rows.map (wideBoxOfRat den)) T ≤
      2 * (((wideBoxOfRat den b.virtualBox).multiplicity : ℝ) *
        boxHalfWidth (wideBoxOfRat den b.virtualBox) *
        gvBoxLipWeight H T (wideBoxOfRat den b.virtualBox)) := by
  obtain ⟨hbase, hcount, hrows⟩ := hgood
  set v := wideBoxOfRat den b.virtualBox
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hv1 : (1 : ℝ) ≤ (v.lower : ℝ) := by
    simp only [v, wideBoxOfRat, MidErrBand.virtualBox, Rat.cast_div, Rat.cast_natCast]
    exact (one_le_div hdenR).mpr (by exact_mod_cast hbase)
  have hw_nn : 0 ≤ gvBoxLipWeight H T v := by
    unfold gvBoxLipWeight
    simp only [hv1, ↓reduceIte]
    have hv0 : (0 : ℝ) < (v.lower : ℝ) := lt_of_lt_of_le zero_lt_one hv1
    positivity
  set c : ℝ := ((b.width : ℝ) / (den : ℝ)) * gvBoxLipWeight H T v
  have hc_nn : 0 ≤ c := mul_nonneg (by positivity) hw_nn
  have hrow : ∀ p ∈ b.rows,
      2 * (((wideBoxOfRat den p).multiplicity : ℝ) * boxHalfWidth (wideBoxOfRat den p) *
        gvBoxLipWeight H T (wideBoxOfRat den p)) ≤ c := by
    intro p hp
    obtain ⟨hge, hle, hwid⟩ := hrows p hp
    have hlo_le : (v.lower : ℝ) ≤ ((wideBoxOfRat den p).lower : ℝ) := by
      simp only [v, wideBoxOfRat, MidErrBand.virtualBox, Rat.cast_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hge) hdenR.le
    rw [two_mul_boxTerm_wideBoxOfRat hle]
    exact (mul_le_mul_of_nonneg_left (gvBoxLipWeight_antitone hT hv1 hlo_le) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hwid) hdenR.le) hw_nn)
  have hcnt : (b.rows.length : ℝ) * c ≤ (b.count : ℝ) * c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hc_nn
  refine ((gvMidErrConstWeighted_sum_le b.rows hrow).trans hcnt).trans_eq ?_
  rw [two_mul_boxTerm_wideBoxOfRat (show b.virtualBox.1 ≤ b.virtualBox.2 from Nat.le_add_right _ _)]
  dsimp only [c, v, MidErrBand.virtualBox]
  rw [Nat.add_sub_cancel_left, Nat.cast_mul]; ring

theorem gvMidErrConstWeighted_grouped_le {H T : ℝ} {den : ℕ}
    (hden : 0 < den) (hH : 0 < H) (hT : 0 ≤ T) {bs : List MidErrBand}
    (hgood : ∀ b ∈ bs, b.Good den) :
    gvMidErrConstWeighted H ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat den)) T ≤
      gvMidErrConstWeighted H ((bs.map MidErrBand.virtualBox).map (wideBoxOfRat den)) T := by
  induction bs with
  | nil => exact le_rfl
  | cons b rest ih =>
    have h1 := gvMidErrConstWeighted_band_le hden hH hT (hgood b (List.mem_cons_self ..))
    have h2 := ih (fun q hq => hgood q (List.mem_cons_of_mem _ hq))
    simp only [gvMidErrConstWeighted, List.flatMap_cons, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append] at h1 h2 ⊢
    linarith

/-- **Grouped Band Midpoint Error Soundness**:
    Only the small list `bs.map MidErrBand.virtualBox` enters `checkGVMidErrWeightedRatQ30`,
    while the conclusion bounds `gvMidErrConstWeighted` for the FULL original row list
    `bs.flatMap MidErrBand.rows`! -/
theorem gvMidErrConstWeighted_grouped_sound {den H tMaxNum limQ30 : ℕ} {Tmax : ℝ}
    {bs : List MidErrBand}
    (hden : 0 < den) (hH : 0 < H) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    (hgood : ∀ b ∈ bs, b.Good den)
    (hok : checkGVMidErrWeightedRatQ30 H tMaxNum den limQ30 (bs.map MidErrBand.virtualBox) = true) :
    gvMidErrConstWeighted (H : ℝ) ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat den)) Tmax ≤
      (limQ30 : ℝ) / Q30R' :=
  (gvMidErrConstWeighted_grouped_le hden (by exact_mod_cast hH : (0 : ℝ) < (H : ℝ)) hT0 hgood).trans
    (checkGVMidErrWeightedRatQ30_sound hT0 hTle hok)

/-- **96-Band Top-Height Scaled Midpoint Error Certificate (`H = 3.15 × 10¹⁰`, `E ≤ 0.01606361 < 0.02`)**:
    For ANY scaling factor `s ≥ 1` (e.g. `s = 1` for Q20 `den = 2^20`, or **`s = 2^60` for full Q80**
    `den = 2^80` with ZERO rounding of real zero midpoints!), any list of height-band blocks
    whose virtual summaries equal `topBands96.map (scalePair s)` automatically satisfies
    `gvMidErrConstWeighted 3.15e10 ((bs.flatMap rows).map (wideBoxOfRat (1048576 * s))) T ≤ 17248165 / 2^30`! -/
theorem gvMidErrConstWeighted_topBands96_scaled_le {s : ℕ} (hs : 0 < s)
    {bs : List MidErrBand} {Tmax : ℝ} (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ 44)
    (hgood : ∀ b ∈ bs, b.Good (1048576 * s))
    (hsum : bs.map MidErrBand.virtualBox = topBands96.map (scalePair s)) :
    gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ)
        ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat (1048576 * s))) Tmax ≤
      (17248165 : ℝ) / Q30R' := by
  refine (gvMidErrConstWeighted_grouped_le (Nat.mul_pos (by decide) hs)
    (by norm_num : (0 : ℝ) < ((31500000000 : ℕ) : ℝ)) hT0 hgood).trans ?_
  rw [hsum, List.map_map]
  have hcomp : wideBoxOfRat (1048576 * s) ∘ scalePair s = wideBoxOfRat 1048576 :=
    funext fun p => wideBoxOfRat_scalePair hs 1048576 p
  rw [hcomp]
  exact checkGVMidErrWeightedRatQ30_sound hT0 (by exact_mod_cast hTle : Tmax ≤ ((44 : ℕ) : ℝ)) topBands96_ok

/-- **Production Grouped + Pointwise-Coupled `Buthe.PsiBoundOn (10^18) (10^19)` for ANY `H ∈ [2e10, 4e10]`**:
    Eliminates BOTH the Q30 per-row rounding wall AND the unsatisfiable uniform top-decade cap!
    - Keeps `H` tunable (`2 × 10¹⁰ ≤ H ≤ 4 × 10¹⁰`),
    - Validates `gvMidErrConstWeighted` via compact grouped band summaries (`bs.map virtualBox`),
    - Couples the exact local static term `√x * (b_+(2π/H) - 1)` (resp. `1 - b_-`) with `-gvBoxSumM`
      (resp. `+gvBoxSumm`) AT THE SAME POINT `x`. -/
theorem psiBoundOn_1e18_1e19_grouped_pointwise_OAI_RH
    {H den limQ30 : ℕ}
    (hHLo : 20000000000 ≤ (H : ℝ)) (hHHi : (H : ℝ) ≤ 40000000000)
    (hden : 0 < den)
    {bs : List MidErrBand}
    (hgood : ∀ b ∈ bs, b.Good den)
    (hval : ValidWideZeroList 0 H ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat den)))
    (hmid : checkGVMidErrWeightedRatQ30 H 44 den limQ30 (bs.map MidErrBand.virtualBox) = true)
    (hBound : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let boxes := (bs.flatMap MidErrBand.rows).map (wideBoxOfRat den);
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes + (limQ30 : ℝ) / Q30R' ≤ 9399 / 10000 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes + (limQ30 : ℝ) / Q30R' ≤ 9399 / 10000) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  have hlog0 : 0 ≤ Real.log ((10 ^ 19 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hlog44 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ ((44 : ℕ) : ℝ) := by
    have := log_1e19_le_gv_tHi; push_cast; linarith
  have hHpos : 0 < H := by
    have : (0 : ℝ) < (H : ℝ) := by linarith
    exact_mod_cast this
  have hmidR := gvMidErrConstWeighted_grouped_sound hden hHpos hlog0 hlog44 hgood hmid
  refine psiBoundOn_1e18_1e19_pointwise_OAI_RH hHLo hHHi hval fun x hxLo hxHi => ?_
  have ⟨hU, hD⟩ := hBound x hxLo hxHi
  constructor <;> linarith

/-- **Production 96-Band Scaled (Q20 / Q80) + Pointwise-Coupled `Buthe.PsiBoundOn (10^18) (10^19)` at `H = 3.15 × 10¹⁰`**:
    Uses `topBands96_ok` (`midErr ≤ 17248165 / 2^30 = 0.01606361 < 0.0161`) and supports arbitrary
    scaled denominators `1048576 * s` (e.g. `s = 2^60` for full Q80 boxes!).
    Requires pointwise `√x * (b_+(2π/H) - 1) - gvBoxSumM ≤ 9238 / 10000` (and lower analog),
    where `0.9238 + 0.016064 + 0.0001 = 0.939964 < 0.94` — satisfiable with `~0.0436` headroom
    even at the `x ≈ 1.3251e18` prefix peak (`0.88015 < 0.9238`)! -/
theorem psiBoundOn_1e18_1e19_topBands96_scaled_pointwise_OAI_RH
    {s : ℕ} (hs : 0 < s)
    {bs : List MidErrBand}
    (hgood : ∀ b ∈ bs, b.Good (1048576 * s))
    (hsum : bs.map MidErrBand.virtualBox = topBands96.map (scalePair s))
    (hval : ValidWideZeroList 0 31500000000 ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat (1048576 * s))))
    (hBound : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let boxes := (bs.flatMap MidErrBand.rows).map (wideBoxOfRat (1048576 * s));
      Real.sqrt x * (bernPos (2 * Real.pi / ((31500000000 : ℕ) : ℝ)) - 1) -
          gvBoxSumM σ ((31500000000 : ℕ) : ℝ) x boxes ≤ 9238 / 10000 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / ((31500000000 : ℕ) : ℝ))) +
          gvBoxSumm σ ((31500000000 : ℕ) : ℝ) x boxes ≤ 9238 / 10000) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  have hlog0 : 0 ≤ Real.log ((10 ^ 19 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hlog44 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ 44 :=
    log_1e19_le_gv_tHi.trans (by norm_num)
  have hmidR := gvMidErrConstWeighted_topBands96_scaled_le hs hlog0 hlog44 hgood hsum
  have hlimR : (17248165 : ℝ) / Q30R' ≤ 161 / 10000 := by unfold Q30R'; norm_num
  refine psiBoundOn_1e18_1e19_pointwise_OAI_RH (by norm_num) (by norm_num) hval fun x hxLo hxHi => ?_
  have ⟨hU, hD⟩ := hBound x hxLo hxHi
  constructor <;> linarith

/-- **DEPRECATED (Unsatisfiable on Full Table — DO NOT USE for Production!)**:
    1. Direct per-row `checkGVMidErrWeightedRatQ30` caps `rawBoxes.length ≤ 5,368,709` (`<< 106.96B`).
    2. Uniform `≤ 60 / 100` across `(10¹⁸, 10¹⁹]` is unsatisfiable near `x ≈ 1.325e18` (`osc > 0.7282`).
    Use `psiBoundOn_1e18_1e19_topBands96_scaled_pointwise_OAI_RH` or
    `psiBoundOn_1e18_1e19_grouped_pointwise_OAI_RH` instead! -/
@[deprecated psiBoundOn_1e18_1e19_topBands96_scaled_pointwise_OAI_RH (since := "2026-12-15")]
theorem psiBoundOn_1e18_1e19_of_ratMidCheck_OAI_RH
    {den limQ30 : ℕ} {rawBoxes : List (ℕ × ℕ)}
    (hval : ValidWideZeroList 0 31500000000 (rawBoxes.map (wideBoxOfRat den)))
    (hmid : checkGVMidErrWeightedRatQ30 31500000000 44 den limQ30 rawBoxes = true)
    (hlim : limQ30 ≤ 21474836)
    (hOsc : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x;
      (-gvBoxSumM σ ((31500000000 : ℕ) : ℝ) x (rawBoxes.map (wideBoxOfRat den)) ≤ 60 / 100 ∧
       gvBoxSumm σ ((31500000000 : ℕ) : ℝ) x (rawBoxes.map (wideBoxOfRat den)) ≤ 60 / 100)) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  have hlog0 : 0 ≤ Real.log ((10 ^ 19 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hlog44 : Real.log ((10 ^ 19 : ℕ) : ℝ) ≤ (44 : ℕ) := by
    have := log_1e19_le_gv_tHi; push_cast; linarith
  have hmidR := checkGVMidErrWeightedRatQ30_sound hlog0 hlog44 hmid
  have hlimR : (limQ30 : ℝ) / Q30R' ≤ 2 / 100 := by
    have h1 : (limQ30 : ℝ) ≤ 21474836 := by exact_mod_cast hlim
    unfold Q30R'; linarith
  refine psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH (by norm_num) hval (by norm_num) ?_
  intro x hxLo hxHi
  have ⟨hF1, hF2⟩ := gv_static_floor_1e19_H315e8 hxLo hxHi
  have ⟨h1, h2⟩ := hOsc x hxLo hxHi
  constructor <;> linarith

#print axioms checkGVMidErrWeightedRatQ30_sound
#print axioms checkMidErrBandRows_sound
#print axioms gvMidErr800_1e19_le
#print axioms gvMidErrConstWeighted_grouped_sound
#print axioms gvMidErrConstWeighted_topBands96_scaled_le
#print axioms gvActive300_1e18_1e19_H315e8_bound
#print axioms psiBoundOn_1e18_1e19_grouped_pointwise_OAI_RH
#print axioms psiBoundOn_1e18_1e19_topBands96_scaled_pointwise_OAI_RH

end
end Buthe.Opt.Stage3BandlimitedEndToEnd
