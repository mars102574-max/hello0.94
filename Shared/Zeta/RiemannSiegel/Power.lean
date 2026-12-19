/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Zeta.Analysis.Complex.Arg
public import Zeta.Analysis.Complex.Cpow
public import Zeta.RiemannSiegel.Line

@[expose] public section

open Complex

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def slantArg (x : ℂ) : ℝ := (exp ((π / 4 : ℝ) * I) * x).arg - π / 4

noncomputable def slantLog (x : ℂ) : ℂ := (Real.log ‖x‖ : ℂ) + (slantArg x : ℂ) * I

noncomputable def slantCpow (x s : ℂ) : ℂ :=
  exp (-((π / 4 : ℝ) * I * s)) * (exp ((π / 4 : ℝ) * I) * x) ^ s

theorem slantCpow_eq_exp_mul_slantLog {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    slantCpow x s = exp (s * slantLog x) := by
  rw [slantCpow, Complex.cpow_def_of_ne_zero (mul_ne_zero (exp_ne_zero _) hx), ← exp_add,
    Complex.log, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, slantLog, slantArg]
  congr 1
  push_cast
  ring

theorem slantLog_eq_log {x : ℂ} (hx : 0 < x.re) : slantLog x = Complex.log x := by
  have hpi := Real.pi_pos
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  rw [slantLog, slantArg, Complex.arg_exp_ofReal_mul_I_mul (fun h ↦ by simp [h] at hx)
    ⟨by linarith, by linarith⟩, add_sub_cancel_right, Complex.log]

theorem slantCpow_of_exp_pi_div_four_mul_I_mul_eq {x : ℂ} {ρ φ : ℝ} (hρ : 0 < ρ) (hφ₁ : -π < φ)
    (hφ₂ : φ ≤ π) (hx : exp ((π / 4 : ℝ) * I) * x = (ρ : ℂ) * exp ((φ : ℝ) * I)) (u : ℂ) :
    slantCpow x u = (ρ : ℂ) ^ u * exp ((φ - π / 4 : ℝ) * I * u) := by
  rw [slantCpow, hx, Complex.ofReal_mul_exp_mul_I_cpow hρ hφ₁ hφ₂ u, ← mul_assoc,
    mul_comm (exp (-(((π / 4 : ℝ) : ℂ) * I * u))) ((ρ : ℂ) ^ u), mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

theorem slantCpow_ofReal {r : ℝ} (hr : 0 < r) (s : ℂ) : slantCpow (r : ℂ) s = (r : ℂ) ^ s := by
  have hpi := Real.pi_pos
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hr (φ := π / 4) (by linarith) (by linarith)
    (mul_comm _ _) s, sub_self, Complex.ofReal_zero, zero_mul, zero_mul, exp_zero, mul_one]

theorem slantCpow_ofReal_mul_exp_pi_div_four_mul_I {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    slantCpow ((ρ : ℂ) * exp ((π / 4 : ℝ) * I)) u = (ρ : ℂ) ^ u * exp ((π / 4 : ℝ) * I * u) := by
  have hpi := Real.pi_pos
  have hrot : exp ((π / 4 : ℝ) * I) * ((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = (ρ : ℂ) * exp ((π / 2 : ℝ) * I) := by
    rw [show ((π / 2 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
    linear_combination (ρ : ℂ) * Complex.exp_pi_div_four_mul_I_mul_self
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hρ (by linarith) (by linarith) hrot u,
    show π / 2 - π / 4 = π / 4 by ring]

theorem slantCpow_neg_ofReal_mul_exp_pi_div_four_mul_I {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    slantCpow (-((ρ : ℂ) * exp ((π / 4 : ℝ) * I))) u
      = (ρ : ℂ) ^ u * exp ((-(3 * π / 4) : ℝ) * I * u) := by
  have hpi := Real.pi_pos
  have hrot : exp ((π / 4 : ℝ) * I) * -((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = (ρ : ℂ) * exp ((-(π / 2) : ℝ) * I) := by
    rw [show ((-(π / 2) : ℝ) : ℂ) * I = -((π : ℂ) / 2 * I) by push_cast; ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
    linear_combination (-(ρ : ℂ)) * Complex.exp_pi_div_four_mul_I_mul_self
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hρ (by linarith) (by linarith) hrot u,
    show -(π / 2) - π / 4 = -(3 * π / 4) by ring]

theorem differentiableAt_slantCpow (s : ℂ) {x : ℂ} (hx : exp ((π / 4 : ℝ) * I) * x ∈ slitPlane) :
    DifferentiableAt ℂ (fun y ↦ slantCpow y s) x :=
  (((by fun_prop : DifferentiableAt ℂ (fun y : ℂ ↦ exp ((π / 4 : ℝ) * I) * y) x).cpow
    (by fun_prop) hx).const_mul _)

theorem norm_slantCpow {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    ‖slantCpow x s‖ = ‖x‖ ^ s.re / Real.exp (slantArg x * s.im) := by
  have hre : (-(((π / 4 : ℝ) : ℂ) * I * s)).re = π / 4 * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [slantCpow, norm_mul, Complex.norm_cpow_of_ne_zero (mul_ne_zero (exp_ne_zero _) hx),
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, hre, slantArg, sub_mul,
    Real.exp_sub]
  field_simp

theorem slantArg_line {a : ℝ} (ha : 0 < a) (w : ℝ) :
    slantArg (line a w) = Real.arctan ((a + 2 * w) / a) - π / 4 := by
  have hre : (exp ((π / 4 : ℝ) * I) * line a w).re = Real.sqrt 2 / 2 * a := by
    rw [exp_pi_div_four_mul_I_mul_line]; simp
  have him : (exp ((π / 4 : ℝ) * I) * line a w).im = Real.sqrt 2 / 2 * (a + 2 * w) := by
    rw [exp_pi_div_four_mul_I_mul_line]; simp
  rw [slantArg, Complex.arg_eq_arctan (by rw [hre]; positivity), hre, him,
    mul_div_mul_left _ _ (by positivity : Real.sqrt 2 / 2 ≠ 0)]

theorem abs_slantArg_line_lt {a : ℝ} (ha : 0 < a) (w : ℝ) : |slantArg (line a w)| < 3 * π / 4 := by
  rw [slantArg_line ha, abs_lt]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((a + 2 * w) / a)],
    by linarith [Real.arctan_lt_pi_div_two ((a + 2 * w) / a), Real.pi_pos]⟩

theorem slantArg_line_mul_im_le (s : ℂ) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    slantArg (line a w) * s.im ≤ 3 * π * |s.im| / 4 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  nlinarith [(abs_slantArg_line_lt ha w).le, abs_nonneg s.im, abs_nonneg (slantArg (line a w))]

theorem continuous_slantLog_line {a : ℝ} (ha0 : 0 < a) :
    Continuous fun w : ℝ ↦ slantLog (line a w) := by
  have hlog : Continuous fun w : ℝ ↦ Real.log ‖line a w‖ :=
    continuous_iff_continuousAt.2 fun w ↦
      (continuous_line a).norm.continuousAt.log (norm_ne_zero_iff.2 (line_ne_zero ha0.ne' w))
  simp only [slantLog, slantArg_line ha0]
  fun_prop

theorem norm_slantLog_line_le {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    ‖slantLog (line a w)‖ ≤ |Real.log (a / Real.sqrt 2)| + a + 3 * π / 4 + 2 * |w| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_log_norm_line_le ha0 w, (abs_slantArg_line_lt ha0 w).le]

end Zeta.RiemannSiegel
