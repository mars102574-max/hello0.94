import Psi094.Corridor.Static
import Psi094.Midpoint.EndToEnd

/-! A bound on the explicit formula residual for all x above 2^32.
The constant includes the extra second order term in shifts. -/
namespace Psi094.Corridor
open Buthe Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.Stage3BandlimitedEndToEnd
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def contour (s t H : ℝ) :=
  2/s + (15600000*t+186400)/H^2 + 3120000000000/(4294967296:ℝ)^2

lemma log_start {x : ℝ} (hx : 4294967296 ≤ x) : 22 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  rw [show Real.exp 22 = (Real.exp 1)^22 by rw [← Real.exp_nat_mul];norm_num]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 272/100) 22).trans (by linarith)

lemma log_stop {x : ℝ} (hl : 0 < x) (hu : x ≤ ((10^19:ℕ):ℝ)) : Real.log x ≤ 44 :=
  (Real.log_le_log hl hu).trans (log_1e19_le_gv_tHi.trans (by norm_num))

lemma log_height {H : ℝ} (hh : 0 < H) (ht : H ≤ 40000000000) :
    Real.log (H+3) ≤ 25 := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  rw [show Real.exp 25 = (Real.exp 1)^25 by rw [← Real.exp_nat_mul];norm_num]
  exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 25)

def bracket (x H : ℝ) :=
  700*(1/((1+1/Real.log x)-1)+8) + 37000000/Real.log x +
    35000*(Real.log (H+3)+25)^2/Real.log x

lemma bracket_le {x H : ℝ} (hl : 4294967296 ≤ x) (hu : x ≤ ((10^19:ℕ):ℝ))
    (hh : 0 < H) (ht : H ≤ 40000000000) : bracket x H ≤ 5700000 := by
  have ha := log_start hl
  have hb := log_stop (by linarith) hu
  have hc := log_height hh ht
  have hd : 0 ≤ Real.log (H+3) := Real.log_nonneg (by linarith)
  have hp : 0 < Real.log x := by linarith
  have he : 37000000/Real.log x ≤ 37000000/22 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hf : 35000*(Real.log (H+3)+25)^2/Real.log x ≤ 35000*2500/22 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hp.le)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha)
    nlinarith
  rw [bracket,show (1+1/Real.log x)-1=1/Real.log x by ring,one_div_one_div]
  linarith

lemma horizontal {x H t : ℝ} (hl : 4294967296 ≤ x) (hu : x ≤ ((10^19:ℕ):ℝ))
    (hh : 0 < H) (ht : H ≤ 40000000000) (h : Real.sqrt x ≤ t) :
    (x^(1+1/Real.log x)/H^2)*bracket x H/Real.sqrt x + Real.sqrt x*(8/H^2) ≤
      15600000*t/H^2 := by
  have hx : 0 < x := by linarith
  have hp := Real.sqrt_pos.mpr hx
  have hpow : x^(1+1/Real.log x) = x*Real.exp 1 := by
    rw [Real.rpow_add hx,Real.rpow_one,Real.rpow_def_of_pos hx,
      mul_one_div_cancel (by linarith [log_start hl] : Real.log x ≠ 0)]
  have he : x^(1+1/Real.log x)/Real.sqrt x = Real.sqrt x * Real.exp 1 := by
    rw [hpow,div_eq_iff hp.ne',mul_right_comm,Real.mul_self_sqrt hx.le]
  rw [show x^(1+1/Real.log x)/H^2*bracket x H/Real.sqrt x + Real.sqrt x*(8/H^2) =
    ((x^(1+1/Real.log x)/Real.sqrt x)*bracket x H + Real.sqrt x*8)/H^2 by ring,he]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_left (bracket_le hl hu hh ht)
      (mul_nonneg hp.le (Real.exp_pos 1).le)
  have hc := mul_le_mul_of_nonneg_left
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 272/100) hp.le
  linarith only [hb,hc,h,hp]

theorem error {x H s t : ℝ} (hl : 4294967296 ≤ x) (hu : x ≤ ((10^19:ℕ):ℝ))
    (hh : 0 < H) (ht : H ≤ 40000000000) (h0 : 0 < s) (hs : s ≤ Real.sqrt x)
    (h : Real.sqrt x ≤ t) :
    gvErrConst (1+1/Real.log x) H x / Real.sqrt x + Real.sqrt x * (8/H^2) ≤
      contour s t H := by
  have hx : 0 < x := by linarith
  have hp := Real.sqrt_pos.mpr hx
  have hc := log_height hh ht
  have hd := horizontal hl hu hh ht h
  have h1 : 2/Real.sqrt x ≤ 2/s := div_le_div_of_nonneg_left (by norm_num) h0 hs
  have h3 : (2*H*(14+Real.log (3+H))/x^(3/2:ℝ))/Real.sqrt x ≤
      3120000000000/(4294967296:ℝ)^2 := by
    have hpow : x^(3/2:ℝ) * Real.sqrt x = x^2 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hx]
      norm_num
    rw [add_comm 3 H,div_div,hpow]
    refine le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg x))
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hl 2))
    nlinarith
  have h4 : ((Real.sqrt x/H^2)*(100000+320*(6*Real.log (H+3)+120)))/Real.sqrt x ≤
      186400/H^2 := by
    rw [show Real.sqrt x/H^2*(100000+320*(6*Real.log (H+3)+120))/Real.sqrt x =
      (100000+320*(6*Real.log (H+3)+120))/H^2 by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  unfold bracket at hd
  unfold gvErrConst contour
  rw [add_div,add_div,add_div,add_div  (15600000*t)]
  linarith only [h1,h3,h4,hd]

#print axioms error
end
end Psi094.Corridor
