/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

open scoped Real

namespace Complex

theorem arg_eq_arctan {z : ℂ} (hz : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [← tan_arg z, Real.arctan_tan h₁ h₂]

theorem arg_exp_ofReal_mul_I_mul {θ : ℝ} {x : ℂ} (hx : x ≠ 0)
    (hθ : arg x + θ ∈ Set.Ioc (-π) π) : arg (exp ((θ : ℂ) * I) * x) = arg x + θ := by
  have hrot : exp ((θ : ℂ) * I) * x
      = (‖x‖ : ℂ) * (cos ((arg x + θ : ℝ) : ℂ) + sin ((arg x + θ : ℝ) : ℂ) * I) := by
    rw [← exp_mul_I]
    push_cast
    rw [show ((arg x : ℂ) + (θ : ℂ)) * I = (arg x : ℂ) * I + (θ : ℂ) * I by ring, exp_add,
      ← mul_assoc, norm_mul_exp_arg_mul_I, mul_comm]
  rw [hrot, arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hx) hθ]

end Complex
