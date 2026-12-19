/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Zeta.RiemannSiegel.Integral

@[expose] public section

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def hankelIntegrand (s : ℂ) (ρ : ℝ) : ℂ :=
  (ρ : ℂ) ^ (-s) * exp (-(π * (ρ : ℂ) ^ 2)) / sin (π * ρ * exp ((π / 4 : ℝ) * I))

noncomputable def hankelIntegral (s : ℂ) : ℂ :=
  ∫ ρ in Set.Ioi (0 : ℝ), hankelIntegrand s ρ

theorem norm_sin_pi_mul_ray_ge' {ρ : ℝ} (hρ : 0 ≤ ρ) :
    π * ρ / Real.sqrt 2 ≤ ‖sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I))‖ := by
  have h := sinh_le_norm_sin_pi_mul_line 0 (ρ / Real.sqrt 2)
  rw [line_zero, show (Real.sqrt 2 * (ρ / Real.sqrt 2) : ℝ) = ρ by
      field_simp, ← mul_assoc, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ / Real.sqrt 2),
    ← mul_div_assoc] at h
  exact (Real.self_le_sinh_iff.2 (by positivity)).trans h

theorem continuousOn_hankelIntegrand (s : ℂ) :
    ContinuousOn (hankelIntegrand s) (Set.Ioi (0 : ℝ)) := by
  have hsin : ∀ ρ ∈ Set.Ioi (0 : ℝ), sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I)) ≠ 0 :=
    fun ρ (hρ : (0 : ℝ) < ρ) ↦
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (norm_sin_pi_mul_ray_ge' hρ.le))
  refine ContinuousOn.div (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop) hsin
  exact ContinuousOn.cpow (by fun_prop) continuousOn_const fun ρ hρ ↦
    mem_slitPlane_iff.2 (Or.inl (by simpa using hρ))

theorem norm_hankelIntegrand_le (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖hankelIntegrand s ρ‖ ≤ Real.sqrt 2 / π * (ρ ^ (-s.re - 1) * Real.exp (-π * ρ ^ 2)) := by
  have hden := norm_sin_pi_mul_ray_ge' hρ.le
  rw [hankelIntegrand, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ,
    show (-((π : ℂ) * (ρ : ℂ) ^ 2)) = (((-π * ρ ^ 2 : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_exp, Complex.ofReal_re, Complex.neg_re]
  calc ρ ^ (-s.re) * Real.exp (-π * ρ ^ 2) / ‖sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I))‖
      ≤ ρ ^ (-s.re) * Real.exp (-π * ρ ^ 2) / (π * ρ / Real.sqrt 2) := by gcongr
    _ = Real.sqrt 2 / π * (ρ ^ (-s.re - 1) * Real.exp (-π * ρ ^ 2)) := by
        rw [Real.rpow_sub hρ, Real.rpow_one]
        field_simp

theorem integrableOn_hankelIntegrand {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (hankelIntegrand s) (Set.Ioi (0 : ℝ)) := by
  refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos
      (by linarith : (-1 : ℝ) < -s.re - 1)).const_mul (Real.sqrt 2 / π))
    ((continuousOn_hankelIntegrand s).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using norm_hankelIntegrand_le s hρ

theorem exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq (ρ : ℝ) :
    exp ((π : ℂ) * I * ((ρ : ℂ) * exp ((π / 4 : ℝ) * I)) ^ 2) = exp (-(π * (ρ : ℂ) ^ 2)) := by
  congr 1
  linear_combination ((π : ℂ) * I * (ρ : ℂ) ^ 2) * Complex.exp_pi_div_four_mul_I_mul_self
    + ((π : ℂ) * (ρ : ℂ) ^ 2) * Complex.I_sq

theorem integrand_ofReal_mul_exp_pi_div_four_mul_I (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    integrand s ((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) * hankelIntegrand s ρ := by
  rw [integrand, kernel_eq_div_two_mul_I_mul_sin,
    slantCpow_ofReal_mul_exp_pi_div_four_mul_I hρ (-s),
    exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq,
    show ((π / 4 : ℝ) : ℂ) * I * (-s) = ((-(π / 4) : ℝ) : ℂ) * I * s by push_cast; ring,
    hankelIntegrand, mul_assoc ((π : ℂ)) ((ρ : ℂ))]
  field_simp

theorem integrand_neg_ofReal_mul_exp_pi_div_four_mul_I (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    integrand s (-((ρ : ℂ) * exp ((π / 4 : ℝ) * I)))
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) * hankelIntegrand s ρ := by
  rw [integrand, slantCpow_neg_ofReal_mul_exp_pi_div_four_mul_I hρ (-s),
    show ((-(3 * π / 4) : ℝ) : ℂ) * I * (-s) = ((3 * π / 4 : ℝ) : ℂ) * I * s by push_cast; ring,
    kernel_neg, kernel_eq_div_two_mul_I_mul_sin,
    exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq, hankelIntegrand,
    mul_assoc ((π : ℂ)) ((ρ : ℂ))]
  field_simp

theorem contourIntegrand_zero_of_pos (s : ℂ) {w : ℝ} (hw : 0 < w) :
    contourIntegrand s 0 w
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) * hankelIntegrand s (Real.sqrt 2 * w) := by
  rw [contourIntegrand, line_zero]
  exact integrand_ofReal_mul_exp_pi_div_four_mul_I s (mul_pos (Real.sqrt_pos.2 two_pos) hw)

theorem contourIntegrand_zero_of_neg (s : ℂ) {w : ℝ} (hw : w < 0) :
    contourIntegrand s 0 w
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) * hankelIntegrand s (Real.sqrt 2 * -w) := by
  rw [contourIntegrand, line_zero,
    show ((Real.sqrt 2 * w : ℝ) : ℂ) = -(((Real.sqrt 2 * -w : ℝ)) : ℂ) by push_cast; ring, neg_mul]
  exact integrand_neg_ofReal_mul_exp_pi_div_four_mul_I s
    (mul_pos (Real.sqrt_pos.2 two_pos) (neg_pos.2 hw))

theorem integrableOn_hankelIntegrand_comp_mul_left {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (fun w : ℝ ↦ hankelIntegrand s (Real.sqrt 2 * w)) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_Ioi_comp_mul_left_iff (hankelIntegrand s) 0 (Real.sqrt_pos.2 two_pos)).2
    (by simpa using integrableOn_hankelIntegrand hs)

theorem integrableOn_contourIntegrand_zero_Ioi {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (contourIntegrand s 0) (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun ((integrableOn_hankelIntegrand_comp_mul_left hs).const_mul _)
    (fun _ hw ↦ (contourIntegrand_zero_of_pos s hw).symm) measurableSet_Ioi

theorem integrableOn_contourIntegrand_zero_Iic {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (contourIntegrand s 0) (Set.Iic (0 : ℝ)) := by
  have hneg : IntegrableOn (fun w : ℝ ↦ hankelIntegrand s (Real.sqrt 2 * -w))
      (Set.Iio (0 : ℝ)) := by
    simpa using (integrableOn_hankelIntegrand_comp_mul_left hs).comp_neg
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  exact IntegrableOn.congr_fun (hneg.const_mul _)
    (fun w hw ↦ (contourIntegrand_zero_of_neg s hw).symm) measurableSet_Iio

theorem integrable_contourIntegrand_zero {s : ℂ} (hs : s.re < 0) :
    Integrable (contourIntegrand s 0) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨integrableOn_contourIntegrand_zero_Iic hs, integrableOn_contourIntegrand_zero_Ioi hs⟩

theorem contourIntegral_zero_eq_neg_exp_mul_sin_mul_hankelIntegral {s : ℂ} (hs : s.re < 0) :
    contourIntegral s 0
      = -(exp ((π / 4 : ℝ) * I * (1 + s)) * sin ((π : ℂ) * s / 2)) * hankelIntegral s := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs2.ne'
  have hscale : ∀ c : ℂ, (∫ w in Set.Ioi (0 : ℝ), c * hankelIntegrand s (Real.sqrt 2 * w))
      = c * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := fun c ↦ by
    rw [integral_const_mul, integral_comp_mul_left_Ioi (hankelIntegrand s) 0 hs2, mul_zero,
      Complex.real_smul, hankelIntegral]
    push_cast
    ring
  have hIoi : (∫ w in Set.Ioi (0 : ℝ), contourIntegrand s 0 w)
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ contourIntegrand_zero_of_pos s hw]
    exact hscale _
  have hIic : (∫ w in Set.Iic (0 : ℝ), contourIntegrand s 0 w)
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := by
    have hflip := integral_comp_neg_Ioi (0 : ℝ) (contourIntegrand s 0)
    rw [neg_zero] at hflip
    rw [← hflip, setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      simpa only [neg_neg] using contourIntegrand_zero_of_neg s (neg_lt_zero.2 hw)]
    exact hscale _
  have hsum : exp ((-(π / 4) : ℝ) * I * s) / (2 * I) + -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I))
      = -(exp ((π / 4 : ℝ) * I * s) * sin ((π : ℂ) * s / 2)) := by
    rw [show ((-(π / 4) : ℝ) : ℂ) * I * s
        = ((π / 4 : ℝ) : ℂ) * I * s + -((π : ℂ) * s / 2 * I) by push_cast; ring,
      show ((3 * π / 4 : ℝ) : ℂ) * I * s
        = ((π / 4 : ℝ) : ℂ) * I * s + (π : ℂ) * s / 2 * I by push_cast; ring,
      exp_add, exp_add, ← sub_eq_add_neg, div_sub_div_same, ← mul_sub,
      div_eq_iff (by simp : (2 * I : ℂ) ≠ 0)]
    linear_combination (-exp (((π / 4 : ℝ) : ℂ) * I * s)) *
      Complex.exp_mul_I_sub_exp_neg_mul_I ((π : ℂ) * s / 2)
  have hrot : (1 + I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = exp ((π / 4 : ℝ) * I) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 :=
      mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [inv_eq_one_div, mul_one_div, div_eq_iff hne, Complex.exp_pi_div_four_mul_I]
    push_cast
    linear_combination (-(1 : ℂ) / 2 - I / 2) * h2
  rw [contourIntegral, ← intervalIntegral.integral_Iic_add_Ioi
      (integrableOn_contourIntegrand_zero_Iic hs) (integrableOn_contourIntegrand_zero_Ioi hs),
    hIic, hIoi,
    show ((π / 4 : ℝ) : ℂ) * I * (1 + s) = ((π / 4 : ℝ) : ℂ) * I + ((π / 4 : ℝ) : ℂ) * I * s by
      ring, exp_add]
  linear_combination
    ((1 + I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) * hsum
      - (exp (((π / 4 : ℝ) : ℂ) * I * s) * sin ((π : ℂ) * s / 2) * hankelIntegral s) * hrot

end Zeta.RiemannSiegel
