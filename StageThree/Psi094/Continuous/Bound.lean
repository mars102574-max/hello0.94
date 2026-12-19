import Psi094.Weight.Pair

/-! Uniform frequency-weighted bound for the actual two coefficients.
Multiplication by the frequency cancels the pole, including at zero. -/
namespace Psi094.Continuous
open Complex Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

lemma fixed_le {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) : ‖fixed (u y)‖ ≤ 2 := by
  have hz : ‖u y‖ ≤ 4/5 := (y_norm hy hu).2.2.trans (by norm_num)
  have h := norm_sub_norm_le (fixed (u y)) (series (u y))
  rw [norm_sub_rev] at h
  linarith [fixed_error hz,series_le hz]

lemma ctrl {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) : ‖frozenJ y‖ ≤ 2 := by
  have yn : ‖(y:ℂ)‖ = y := by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg hy]
  have ym : ‖1-(y:ℂ)‖ = 1-y := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
  have yp : ‖1+(y:ℂ)‖ = 1+y := by
    rw [← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1+y)]
  have hr : ‖2*(y:ℂ)/(1+y)‖ ≤ 1 := by
    rw [norm_div,norm_mul,yn,yp,Complex.norm_ofNat]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have ht : ‖2*(y:ℂ)*(1-y)‖ ≤ 1/2 := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,ym,yn]
    nlinarith [sq_nonneg (2*y-1)]
  unfold frozenJ
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add hr (mul_le_mul ht (fixed_le hy hu) (norm_nonneg _) (by norm_num))).trans
    (by norm_num)

lemma pole_le {γ : ℝ} (_h : 0 ≤ γ) : ‖1 / line γ‖*γ ≤ 1 := by
  have hp : 0 < ‖line γ‖ := lt_of_lt_of_le
    (by simp [line]) (Complex.re_le_norm (line γ))
  have hle : γ ≤ ‖line γ‖ := by
    simpa [line] using Complex.im_le_norm (line γ)
  rw [norm_div,norm_one,div_mul_eq_mul_div,one_mul]
  exact (div_le_one hp).mpr hle

lemma tilt_le {p y : ℝ} (hp : |p| ≤ 4) (hy : 0 ≤ y) (hu : y ≤ 1) :
    ‖(p:ℂ)*(1-y)+I*frozenJ y‖ * y ≤ 3 := by
  have ym : ‖1-(y:ℂ)‖ = 1-y := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hy).trans ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs,ym,norm_mul,norm_I,one_mul]
  have hb : |p| *(1-y)+‖frozenJ y‖ ≤ 4*(1-y)+2 :=
    add_le_add (mul_le_mul_of_nonneg_right hp (by linarith)) (ctrl hy hu)
  exact (mul_le_mul_of_nonneg_right hb hy).trans (by nlinarith [sq_nonneg (2*y-1)])

theorem coeff_le {p H γ : ℝ} (hp : |p| ≤ 4) (hh : 0 < H)
    (hg : 0 ≤ γ) (hu : γ ≤ H) :
    ‖frozen p H γ‖ * γ ≤ 4 := by
  have ht := tilt_le hp (div_nonneg hg hh.le) ((div_le_one hh).mpr hu)
  unfold frozen
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hg).trans ?_
  rw [add_mul]
  refine (add_le_add (pole_le hg) (le_refl _)).trans ?_
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hh,div_mul_eq_mul_div,mul_div_assoc]
  linarith only [ht]

#print axioms coeff_le
end
end Psi094.Continuous
