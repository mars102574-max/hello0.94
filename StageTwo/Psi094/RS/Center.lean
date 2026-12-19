/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Zeta.RiemannSiegel.InnerSharp
import all Zeta.RiemannSiegel.Saddle

/-! Adapted from the saddle expansion in Zeta.RiemannSiegel.Saddle.
Keep the factor 1/(1−|u|) for the central part of a large saddle. -/

public section
open Complex MeasureTheory
open scoped Real
namespace Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000
set_option Elab.async false

private theorem log_small_ratio {u : ℂ} (hu : ‖u‖ ≤ 3/100) (n : ℕ) :
    ‖Complex.log (1 + u) - Complex.logTaylor (n + 1) u‖ ≤
      104/100 * ‖u‖ ^ (n+1) / (n+1) := by
  have hu1 : ‖u‖ < 1 := by linarith
  have hinv : (1 - ‖u‖)⁻¹ ≤ 104/100 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine (Complex.norm_log_sub_logTaylor_le n hu1).trans ?_
  rw [mul_comm (104/100:ℝ)]
  gcongr

theorem small_saddle_linear {t : ℝ} (ht : 0 < t) {x : ℂ}
    (hx : ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ≤ 3 / 100 * Real.sqrt (t / (2 * π))) :
    ‖saddleDiscrepancy t x
        - saddleLinear (x - (Real.sqrt (t / (2 * π)) : ℂ)) / (Real.sqrt (t / (2 * π)) : ℂ)‖
      ≤ (26 / 100 * ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ^ 2
          + 52 / 100 * π * ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ^ 4) / (t / (2 * π)) := by
  have hT0 : 0 < t / (2 * π) := by positivity
  have hS : 0 < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  set S : ℝ := Real.sqrt (t / (2 * π))
  set n : ℝ := ‖x - (S : ℂ)‖ with hn
  have hSne : ((S : ℝ) : ℂ) ≠ 0 := by simpa using hS.ne'
  have hS0 : S ≠ 0 := hS.ne'
  have hTS : t / (2 * π) = S ^ 2 := (Real.sq_sqrt hT0.le).symm
  have hTS' : ((t / (2 * π) : ℝ) : ℂ) = (S : ℂ) ^ 2 := by rw [hTS]; push_cast; ring
  -- reparametrise by `u = y/√T`
  set u : ℂ := (x - (S : ℂ)) / (S : ℂ) with hu_def
  have hunorm : ‖u‖ = n / S := by
    rw [hu_def, norm_div, hn, Complex.norm_real, Real.norm_of_nonneg hS.le]
  have hu' : ‖u‖ ≤ 3/100 := (hunorm.le.trans ((div_le_iff₀ hS).mpr hx))
  have hu : ‖u‖ ≤ 1 / 2 := by linarith
  have hxS : x - (S : ℂ) = (S : ℂ) * u := by
    rw [hu_def]
    field_simp
  have hxu : x = (S : ℂ) * (1 + u) := by linear_combination hxS
  -- subtracting `P₁(y)/√T` promotes the second-order Taylor polynomial to the third-order one
  have hkey : saddleDiscrepancy t x - saddleLinear (x - (S : ℂ)) / (S : ℂ)
      = -(1 / 2) * (Complex.log (1 + u) - Complex.logTaylor 2 u)
        - 2 * π * I * ((t / (2 * π) : ℝ) : ℂ)
          * (Complex.log (1 + u) - Complex.logTaylor 4 u) := by
    have hΔ : saddleDiscrepancy t x
        = -(1 / 2) * Complex.log (1 + u) - 2 * π * I * ((t / (2 * π) : ℝ) : ℂ)
            * (Complex.log (1 + u) - Complex.logTaylor 3 u) := by
      conv_lhs => rw [hxu]
      exact saddleDiscrepancy_eq_log_sub_logTaylor ht hu
    rw [hΔ, logTaylor_two, logTaylor_three, logTaylor_four, saddleLinear, hxS, hTS']
    field_simp
    ring
  have hlog2 : ‖Complex.log (1 + u) - Complex.logTaylor 2 u‖ ≤ 52/100 * ‖u‖ ^ 2 := by
    have h := log_small_ratio hu' 1
    norm_num at h
    linarith
  have hlog4 : ‖Complex.log (1 + u) - Complex.logTaylor 4 u‖ ≤ 26/100 * ‖u‖ ^ 4 := by
    have h := log_small_ratio hu' 3
    norm_num at h
    linarith
  rw [hkey]
  refine (norm_neg_half_sub_two_pi_mul_I_mul_le hT0.le hlog2 hlog4).trans_eq ?_
  rw [hunorm, hTS]
  field_simp
  <;> ring

#print axioms small_saddle_linear

end
end Zeta.RiemannSiegel

