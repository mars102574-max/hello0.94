/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Psi094.RS.Integral
import all Zeta.RiemannSiegel.FirstOrder

/-! Contour algebra adapted from FirstOrder. The inner integral costs 0.36,
the two remaining integrals cost 0.005 and 0.05. -/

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
theorem contour {t : ℝ} (ht : 10000 ≤ t / (2 * π))
    {ν : ℕ} (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
        - saddleFactor t ν * (modelIntegral ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2)
            - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2))
                  ((Real.sqrt (t / (2 * π)) - ν : ℝ)) / (96 * (π : ℂ) ^ 2)
                / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ))‖
      ≤ 83 / 200 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  -- the three regional estimates, the exact factorisation and the two integrands
  have hinner := inner ht hν hν'
  have h16 : 16 ≤ t / (2 * π) := by linarith
  have hlin := norm_integral_linear_add_iteratedDeriv_three_modelIntegral_le h16 hν hν'
  have houter := norm_integral_outer_le' h16 hν hν'
  have hfac := contourIntegral_sub_mul_modelIntegral ht0 ν
  have hFint := integrable_modelIntegrand_mul_exp_saddleDiscrepancy_sub_one ht0 ν
  have hLint := integrable_modelIntegrand_mul_saddleLinear_div
    ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ) ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)
  -- abbreviations for the saddle `√T`, the fractional part `p` and the splitting radius
  set S : ℝ := Real.sqrt (t / (2 * π))
  set p : ℝ := S - (ν : ℝ)
  set W : ℝ := sharpSplitRadius t
  set D : ℂ := iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
    / (S : ℂ)
  -- the inner estimate is stated for the difference of the two integrands; split it
  rw [funext fun w : ℝ ↦ mul_sub (modelIntegrand (p : ℂ) (1 / 2) w)
      (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)
      (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ)),
    integral_sub hFint.integrableOn hLint.integrableOn] at hinner
  -- the whole line is the inner region, the linear term and the outer region
  have hkey : (1 + I) * (∫ w : ℝ, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)) + D
      = (1 + I) * ((∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
              * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1))
            - ∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
                * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ)))
        + ((1 + I) * (∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
              * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))) + D)
        + (1 + I) * ∫ w in (Set.Icc (-W) W)ᶜ, modelIntegrand (p : ℂ) (1 / 2) w
              * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1) := by
    rw [← integral_add_compl measurableSet_Icc hFint]
    ring
  have hbound : ‖(1 + I) * (∫ w : ℝ, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)) + D‖
      ≤ 83 / 200 / (t / (2 * π)) := by
    rw [hkey]
    refine norm_add₃_le.trans ((add_le_add (add_le_add hinner hlin) houter).trans ?_)
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hT0]
    norm_num
  rw [show contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
        - saddleFactor t ν * (modelIntegral (p : ℂ) (1 / 2) - D)
      = saddleFactor t ν * ((1 + I) * (∫ w : ℝ, modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)) + D) by
      linear_combination hfac,
    norm_mul, norm_saddleFactor ht0 ν]
  refine (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hT0.le _)).trans_eq ?_
  rw [← rpow_neg_quarter_div_self hT0]
  ring

#print axioms contour
end Narrow

end
end Zeta.RiemannSiegel

