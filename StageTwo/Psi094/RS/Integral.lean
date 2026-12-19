/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Psi094.RS.Point

/-! Integration adapted from InnerSharp with the two new rational Gaussians.
For T ≥ 10000 the constant 2.99 becomes 0.36. -/

public section
open Complex MeasureTheory
open scoped Real
namespace Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000
set_option Elab.async false

namespace Narrow
theorem inner {t : ℝ} (ht : 10000 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖(1 + I) * ∫ w in Set.Icc (-sharpSplitRadius t) (sharpSplitRadius t),
        modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
              - saddleLinear (line (1 / 2) w - ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ))
                  / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ))‖
      ≤ 36 / 100 / (t / (2 * π)) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  -- abbreviations for the splitting radius, the saddle `√T` and the fractional part `p`
  set W : ℝ := sharpSplitRadius t with hWdef
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set p : ℝ := S - (ν : ℝ) with hpdef
  clear_value p S W
  have hS100 : 100 ≤ S := by
    rw [hSdef]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hW : W = (S - 1) / (2 * Real.sqrt 2) := by rw [hWdef, hSdef, sharpSplitRadius]
  have hκ : |1 / 2 - p| ≤ 1 / 2 := by
    rw [abs_le, hpdef]
    constructor <;> linarith
  -- on the inner region the expansion parameter stays inside the Taylor radius `1/2`
  have hy : ∀ w ∈ Set.Icc (-W) W, ‖line (1 / 2) w - (p : ℂ)‖ ≤ S / 2 := fun w hw ↦ by
    have habs : |w| ≤ W := abs_le.2 ⟨hw.1, hw.2⟩
    rw [hW, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)] at habs
    exact (norm_line_sub_ofReal_le (1 / 2) w p).trans
      (by linarith [(abs_le.1 hκ).1, (abs_le.1 hκ).2])
  let maj : ℝ → ℝ := fun w ↦
    (1/(Real.sqrt 2*(t/(2*π)))) * weight (w+(1/2-p)/2)
  have hmaj0 : ∀ w : ℝ, 0 ≤ maj w := fun _ => mul_nonneg (by positivity) (weight_nonneg _)
  have hmajint : Integrable maj := (weight_int _).const_mul _
  -- integrability of the second-order remainder against the model integrand
  have hExp : Integrable fun w : ℝ ↦ modelIntegrand (p : ℂ) (1 / 2) w
      * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) := by
    have h := integrable_modelIntegrand_mul_exp_saddleDiscrepancy ht0 ν
    rwa [← hSdef, ← hpdef] at h
  have hLin := integrable_modelIntegrand_mul_saddleLinear_div (p : ℂ) (S : ℂ)
  have hFint : Integrable fun w : ℝ ↦ modelIntegrand (p : ℂ) (1 / 2) w
      * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
          - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ)) :=
    (((hExp.sub (integrable_modelIntegrand (p : ℂ) hhalf)).sub hLin)).congr
      (.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring)
  -- the pointwise majorant on the inner region
  have key : ∀ w ∈ Set.Icc (-W) W, ‖modelIntegrand (p : ℂ) (1 / 2) w
      * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
          - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖ ≤ maj w := by
    intro w hw
    exact point ht0 hSdef hS100 hpdef hκ (hy w hw)
  calc ‖(1 + I) * ∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
            - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖
      ≤ Real.sqrt 2 * ∫ w in Set.Icc (-W) W, ‖modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
              - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖ :=
        norm_one_add_I_mul_integral_le _
    _ ≤ Real.sqrt 2 * ∫ w in Set.Icc (-W) W, maj w :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hFint.norm.integrableOn
          hmajint.integrableOn measurableSet_Icc key) hs2.le
    _ ≤ Real.sqrt 2 * ∫ w : ℝ, maj w :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hmajint (.of_forall hmaj0)) hs2.le
    _ = (∫ w : ℝ, weight (w+(1/2-p)/2)) / (t/(2*π)) := by
      unfold maj
      rw [integral_const_mul]
      field_simp
    _ ≤ 36/100 / (t/(2*π)) :=
      div_le_div_of_nonneg_right (integrated _) hT0.le

#print axioms inner
end Narrow

end
end Zeta.RiemannSiegel

