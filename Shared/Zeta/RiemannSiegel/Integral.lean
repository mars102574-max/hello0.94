/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Zeta.RiemannSiegel.Kernel
public import Zeta.RiemannSiegel.Power

@[expose] public section

open Complex MeasureTheory

open scoped Real

namespace Complex

theorem norm_two_mul_I_mul (z : ℂ) : ‖2 * I * z‖ = 2 * ‖z‖ := by simp

theorem norm_one_add_I_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : α → ℂ) : ‖(1 + I) * ∫ w, F w ∂μ‖ ≤ Real.sqrt 2 * ∫ w, ‖F w‖ ∂μ := by
  rw [norm_mul, norm_one_add_I]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.sqrt_nonneg 2)

end Complex

namespace Zeta.RiemannSiegel

noncomputable def integrand (s x : ℂ) : ℂ :=
  slantCpow x (-s) * kernel x

noncomputable def contourIntegrand (s : ℂ) (a w : ℝ) : ℂ :=
  integrand s (line a w)

theorem norm_contourIntegrand (s : ℂ) (a w : ℝ) :
    ‖contourIntegrand s a w‖
      = ‖slantCpow (line a w) (-s) * exp (π * I * line a w ^ 2)‖ /
        (2 * ‖sin (π * line a w)‖) := by
  rw [contourIntegrand, integrand, kernel_eq_div_two_mul_I_mul_sin, ← mul_div_assoc, norm_div,
    norm_two_mul_I_mul]

theorem norm_contourIntegrand_eq_exp (s : ℂ) {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    ‖contourIntegrand s a w‖
      = Real.exp (Real.log ‖line a w‖ * (-s).re + slantArg (line a w) * s.im) *
        (Real.exp (-(2 * π * (a + w) * w)) / (2 * ‖sin (π * line a w)‖)) := by
  have hx0 : line a w ≠ 0 := line_ne_zero ha0.ne' w
  rw [norm_contourIntegrand, norm_mul, norm_slantCpow hx0, Complex.norm_exp_pi_mul_I_mul_sq,
    line_re, line_im, Real.rpow_def_of_pos (norm_pos_iff.2 hx0), Complex.neg_im, mul_neg,
    Real.exp_neg (slantArg (line a w) * s.im), div_inv_eq_mul,
    ← Real.exp_add (Real.log ‖line a w‖ * (-s).re) (slantArg (line a w) * s.im)]
  ring

theorem continuous_contourIntegrand (s : ℂ) {a : ℝ} (ha0 : 0 < a)
    (hsin : ∀ w : ℝ, sin (π * line a w) ≠ 0) : Continuous (contourIntegrand s a) := by
  have hline := continuous_line a
  have hrot : Continuous fun w : ℝ ↦ exp ((π / 4 : ℝ) * I) * line a w := continuous_const.mul hline
  have hpow : Continuous fun w : ℝ ↦ (exp ((π / 4 : ℝ) * I) * line a w) ^ (-s) :=
    hrot.cpow continuous_const fun w ↦ mem_slitPlane_iff.2 <| Or.inl <| by
      rw [re_exp_pi_div_four_mul_I_mul_line]
      exact div_pos ha0 (Real.sqrt_pos.2 two_pos)
  have hker : Continuous fun w : ℝ ↦ kernel (line a w) := by
    simp only [kernel_eq_div_two_mul_I_mul_sin]
    exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by simpa [I_ne_zero] using hsin w
  unfold contourIntegrand integrand slantCpow
  exact (continuous_const.mul hpow).mul hker

theorem norm_contourIntegrand_le_exp {s : ℂ} {a c σ τ : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hsin : ∀ w : ℝ, c ≤ ‖sin (π * line a w)‖) (hσ : |s.re| ≤ σ) (hτ : |s.im| ≤ τ) (w : ℝ) :
    ‖contourIntegrand s a w‖
      ≤ Real.exp (3 * π * τ / 4 + (|Real.log (a / Real.sqrt 2)| + a) * σ + 2 * σ ^ 2 / π +
          π * a ^ 2) / (2 * c) * Real.exp (-(π / 2) * w ^ 2) := by
  have hpi := Real.pi_pos
  set L : ℝ := |Real.log (a / Real.sqrt 2)|
  have hL0 : 0 ≤ L := abs_nonneg _
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans hσ
  have habs : |Real.log ‖line a w‖| ≤ L + a + 2 * |w| := abs_log_norm_line_le ha0 w
  have harg : slantArg (line a w) * s.im ≤ 3 * π * τ / 4 :=
    (slantArg_line_mul_im_le s ha0 w).trans (by gcongr)
  have hlog : Real.log ‖line a w‖ * (-s).re ≤ (L + a) * σ + 2 * σ ^ 2 / π + π / 2 * w ^ 2 := by
    have h1 : Real.log ‖line a w‖ * (-s).re ≤ |Real.log ‖line a w‖| * |s.re| := by
      simpa [abs_mul] using le_abs_self (Real.log ‖line a w‖ * (-s).re)
    have h2 : |Real.log ‖line a w‖| * |s.re| ≤ (L + a + 2 * |w|) * σ :=
      (mul_le_mul_of_nonneg_right habs (abs_nonneg _)).trans (by gcongr)
    have h3 : 2 * σ * |w| ≤ π / 2 * w ^ 2 + 2 * σ ^ 2 / π := by
      rw [← sq_abs w, ← sub_nonneg, show π / 2 * |w| ^ 2 + 2 * σ ^ 2 / π - 2 * σ * |w|
        = (π * |w| - 2 * σ) ^ 2 / (2 * π) by field_simp; ring]
      positivity
    nlinarith [h1, h2, h3]
  have hgauss : -(2 * π * (a + w) * w) ≤ π * a ^ 2 - π * w ^ 2 := by
    nlinarith [sq_nonneg (a + w)]
  rw [norm_contourIntegrand_eq_exp s ha0, ← mul_div_assoc, div_mul_eq_mul_div, ← Real.exp_add,
    ← Real.exp_add]
  gcongr Real.exp ?_ / ?_ <;> linarith [hsin w]

theorem integrable_contourIntegrand (s : ℂ) {a c : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hsin : ∀ w : ℝ, c ≤ ‖sin (π * line a w)‖) : Integrable (contourIntegrand s a) := by
  have hsin0 : ∀ w : ℝ, sin (π * line a w) ≠ 0 := fun w ↦
    norm_pos_iff.1 (lt_of_lt_of_le hc (hsin w))
  exact Integrable.mono' ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < π / 2)).const_mul _)
    (continuous_contourIntegrand s ha0 hsin0).aestronglyMeasurable
    (.of_forall (norm_contourIntegrand_le_exp ha0 hc hsin le_rfl le_rfl))

theorem integrable_contourIntegrand_of_le_half (s : ℂ) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Integrable (contourIntegrand s a) :=
  integrable_contourIntegrand s ha0 (c := min (1 / 2) (a / Real.sqrt 2))
    (lt_min (by norm_num) (by positivity))
    fun w ↦ (min_le_min le_rfl (norm_line_ge a w)).trans (norm_sin_pi_mul_line_ge_min ha0.le ha w)

theorem norm_kernel_line_le {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) (w : ℝ) :
    ‖kernel (line a w)‖
      ≤ Real.exp (π * a ^ 2) / (Real.sqrt 2 * a) * Real.exp (-(π * w ^ 2)) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt' one_pos).2 (by norm_num)
  have hlow : a / Real.sqrt 2 ≤ ‖sin (π * line a w)‖ :=
    le_trans (le_min (by rw [div_le_iff₀ h2]; nlinarith) (norm_line_ge a w))
      (norm_sin_pi_mul_line_ge_min ha0.le ha w)
  rw [kernel_eq_div_two_mul_I_mul_sin, norm_div, Complex.norm_exp_pi_mul_I_mul_sq, line_re,
    line_im, Complex.norm_two_mul_I_mul,
    show Real.exp (π * a ^ 2) / (Real.sqrt 2 * a) * Real.exp (-(π * w ^ 2))
      = Real.exp (π * a ^ 2 + -(π * w ^ 2)) / (2 * (a / Real.sqrt 2)) by
      rw [Real.exp_add, show 2 * (a / Real.sqrt 2) = 2 / Real.sqrt 2 * a by ring, Real.div_sqrt]
      ring]
  gcongr
  nlinarith [sq_nonneg (a + w), Real.pi_pos]

noncomputable def slantIntegral (f : ℂ → ℂ) (a : ℝ) : ℂ :=
  (1 + I) * ∫ w : ℝ, f (line a w)

noncomputable def contourIntegral (s : ℂ) (a : ℝ) : ℂ :=
  (1 + I) * ∫ w : ℝ, contourIntegrand s a w

theorem contourIntegral_eq_slantIntegral (s : ℂ) (a : ℝ) :
    contourIntegral s a = slantIntegral (integrand s) a :=
  rfl

end Zeta.RiemannSiegel
