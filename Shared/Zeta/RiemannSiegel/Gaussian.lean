/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Zeta.RiemannSiegel.Line

@[expose] public section

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

theorem mul_pi_mul_I_mul_line_sub_sq (k : ℂ) (a : ℝ) (c : ℂ) (w : ℝ) :
    k * π * I * (line a w - c) ^ 2
      = -2 * k * π * (w : ℂ) ^ 2 + 2 * k * π * I * ((a : ℂ) - c) * (1 + I) * (w : ℂ)
        + k * π * I * ((a : ℂ) - c) ^ 2 := by
  simp only [line, Complex.ofReal_add]
  linear_combination (k * (π : ℂ) * (w : ℂ) ^ 2 * (I + 2)) * Complex.I_sq

theorem integrable_exp_mul_pi_mul_I_mul_line_sub_sq {k : ℝ} (hk : 0 < k) (a : ℝ) (c : ℂ) :
    Integrable fun w : ℝ ↦ exp ((k : ℂ) * π * I * (line a w - c) ^ 2) := by
  have hb : (-2 * (k : ℂ) * π).re < 0 := by simpa using mul_pos (mul_pos two_pos hk) Real.pi_pos
  exact (integrable_cexp_quadratic' hb _ _).congr
    (.of_forall fun w ↦ (congrArg exp (mul_pi_mul_I_mul_line_sub_sq k a c w)).symm)

theorem integral_exp_mul_pi_mul_I_mul_line_sub_sq {k : ℝ} (hk : 0 < k) (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp ((k : ℂ) * π * I * (line a w - c) ^ 2)
      = exp ((π / 4 : ℝ) * I) / (Real.sqrt k : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hb : (-2 * (k : ℂ) * π).re < 0 := by simpa using mul_pos (mul_pos two_pos hk) Real.pi_pos
  have hval : (k : ℂ) * π * I * ((a : ℂ) - c) ^ 2
      - (2 * k * π * I * ((a : ℂ) - c) * (1 + I)) ^ 2 / (4 * (-2 * (k : ℂ) * π)) = 0 := by
    rw [show (2 * (k : ℂ) * π * I * ((a : ℂ) - c) * (1 + I)) ^ 2
        = -8 * (k : ℂ) ^ 2 * π ^ 2 * I * ((a : ℂ) - c) ^ 2 by
      linear_combination (4 * (k : ℂ) ^ 2 * (π : ℂ) ^ 2 * ((a : ℂ) - c) ^ 2 * (I ^ 2 + 2 * I)) *
        Complex.I_sq]
    field_simp
    ring
  have hhalf : ((π : ℂ) / -(-2 * (k : ℂ) * π)) ^ (1 / 2 : ℂ)
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) / (Real.sqrt k : ℂ) := by
    rw [show (π : ℂ) / -(-2 * (k : ℂ) * π) = ((1 / (2 * k) : ℝ) : ℂ) by push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, show Real.sqrt (1 / (2 * k)) = Real.sqrt 2 / 2 / Real.sqrt k by
        rw [show (1 : ℝ) / (2 * k) = (Real.sqrt 2 / 2 / Real.sqrt k) ^ 2 by
          rw [div_pow, div_pow, Real.sq_sqrt hk.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp, Real.sqrt_sq (by positivity)]]
    push_cast
    ring
  simp only [mul_pi_mul_I_mul_line_sub_sq]
  rw [integral_cexp_quadratic hb, hhalf, hval, exp_zero, mul_one, exp_pi_div_four_mul_I]
  push_cast
  ring

theorem integral_exp_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp (π * I * (line a w - c) ^ 2) = exp ((π / 4 : ℝ) * I) := by
  simpa using integral_exp_mul_pi_mul_I_mul_line_sub_sq one_pos a c

theorem integrable_exp_two_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    Integrable fun w : ℝ ↦ exp (2 * π * I * (line a w - c) ^ 2) := by
  simpa using integrable_exp_mul_pi_mul_I_mul_line_sub_sq two_pos a c

theorem integral_exp_two_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp (2 * π * I * (line a w - c) ^ 2) = (1 + I) / 2 := by
  rw [← exp_pi_div_four_mul_I_div_sqrt_two]
  simpa using integral_exp_mul_pi_mul_I_mul_line_sub_sq two_pos a c

end Zeta.RiemannSiegel
