import Psi094.Corridor.Error

/-! A fixed line controls the power of x. For H ≤ 50 million the
horizontal error has coefficient 5.5 million. The large-height case
uses the same proof with a different bound on log(H+3). -/
namespace Psi094.Corridor.Offset
open Buthe Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

def σ : ℝ := 1+1/512
def contour (s t H C : ℝ) :=
  2/s + (C*t+186400)/H^2 + 3120000000000/(4294967296:ℝ)^2

def loss (L : ℝ) :=
  700*(512+8) + 37000000/22 + 35000*(L+25)^2/22

def bracket (x H : ℝ) :=
  700*(1/(σ-1)+8) + 37000000/Real.log x +
    35000*(Real.log (H+3)+25)^2/Real.log x

variable {x H s t L C : ℝ}

theorem bracket_le (hl : 4294967296 ≤ x) (hh : 0 < H)
    (hc : Real.log (H+3) ≤ L) : bracket x H ≤ loss L := by
  have ha := log_start hl
  have hd : 0 ≤ Real.log (H+3) := Real.log_nonneg (by linarith)
  have hp : 0 < Real.log x := by linarith
  have he : 37000000/Real.log x ≤ 37000000/22 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hf : 35000*(Real.log (H+3)+25)^2/Real.log x ≤ 35000*(L+25)^2/22 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hp.le)
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) ha)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num)
  rw [bracket,loss,show 1/(σ-1) = 512 by norm_num [σ]]
  exact add_le_add (add_le_add le_rfl he) hf

theorem power_le (hx : 0 < x) (hu : x ≤ ((10^19:ℕ):ℝ)) :
    x^σ / Real.sqrt x ≤ Real.sqrt x * (11/10) := by
  have hp := Real.sqrt_pos.mpr hx
  have hlog := log_stop hx hu
  have hg : Real.exp (Real.log x * (1/512)) ≤ 11/10 := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (by norm_num) h.le 11
    have h2 : (Real.exp (Real.log x * (1/512)))^11 ≤ Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      norm_num
      linarith
    linarith [Real.exp_one_lt_d9]
  rw [σ,Real.rpow_add hx,Real.rpow_one,Real.rpow_def_of_pos hx,div_le_iff₀ hp,
      mul_right_comm (Real.sqrt x),Real.mul_self_sqrt hx.le]
  exact mul_le_mul_of_nonneg_left hg hx.le

theorem horizontal (hl : 4294967296 ≤ x) (hu : x ≤ ((10^19:ℕ):ℝ))
    (hh : 0 < H) (hc : Real.log (H+3) ≤ L) (hf : 11/10*loss L + 8 ≤ C)
    (h : Real.sqrt x ≤ t) :
    (x^σ/H^2)*bracket x H/Real.sqrt x + Real.sqrt x*(8/H^2) ≤ C*t/H^2 := by
  have hx : 0 < x := by linarith
  have hp := Real.sqrt_pos.mpr hx
  have hb := mul_le_mul_of_nonneg_left (bracket_le hl hh hc)
      (show 0 ≤ x^σ/Real.sqrt x by positivity)
  have hL : 0 ≤ loss L := by unfold loss; positivity
  have he := mul_le_mul_of_nonneg_right (power_le hx hu) hL
  have hu' := mul_le_mul_of_nonneg_left hf hp.le
  have hv := mul_le_mul_of_nonneg_right h (by linarith only [hL,hf] : 0 ≤ C)
  rw [show x^σ/H^2*bracket x H/Real.sqrt x + Real.sqrt x*(8/H^2) =
    ((x^σ/Real.sqrt x)*bracket x H + Real.sqrt x*8)/H^2 by ring]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hb,he,hu',hv]

theorem error (hl : 4294967296 ≤ x) (hu : x ≤ ((10^19:ℕ):ℝ))
    (hh : 0 < H) (ht : H ≤ 40000000000) (h0 : 0 < s) (hs : s ≤ Real.sqrt x)
    (h : Real.sqrt x ≤ t) (hL : Real.log (H+3) ≤ L)
    (hf : 11/10*loss L + 8 ≤ C) :
    gvErrConst σ H x / Real.sqrt x + Real.sqrt x * (8/H^2) ≤ contour s t H C := by
  have hx : 0 < x := by linarith
  have hp := Real.sqrt_pos.mpr hx
  have hc := log_height hh ht
  have hd := horizontal hl hu hh hL hf h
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
  rw [add_div,add_div,add_div,add_div (C*t)]
  linarith only [h1,h3,h4,hd]

theorem log_small (hh : 0 < H) (ht : H ≤ 50000000) : Real.log (H+3) ≤ 18 := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  rw [show Real.exp 18 = (Real.exp 1)^18 by rw [← Real.exp_nat_mul];norm_num]
  exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 18)

theorem small : 11/10*loss 18 + 8 ≤ 5500000 := by norm_num [loss]
theorem large : 11/10*loss 25 + 8 ≤ 6630000 := by norm_num [loss]

#print axioms error
#print axioms small
#print axioms large
end
end Psi094.Corridor.Offset

