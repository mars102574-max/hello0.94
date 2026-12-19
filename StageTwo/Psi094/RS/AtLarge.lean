/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Psi094.RS.Contour
public import Zeta.RiemannSiegel.Correction
public import Zeta.RiemannSiegel.Theta
public import Zeta.RiemannSiegel.ZeroOrder
import all Zeta.RiemannSiegel.FirstOrder

/-! Phase conversion adapted from FirstOrder. Combining the improved contour
with less than 0.0095 for the phase gives the coefficient 1679/2000. -/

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
theorem exact_phase {t : ℝ}
    (ht : 10000 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    |Zeta.hardyZ t - mainSum t ν
        + (-1) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ν)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ν) / Real.sqrt (t / (2 * π)))|
      ≤ 1679 / 2000 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
  have hpi := Real.pi_gt_three
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have ht32 : 32 * π ≤ t := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)] at ht
    linarith
  have hS0 : (0 : ℝ) < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  have hS4 : (4 : ℝ) ≤ Real.sqrt (t / (2 * π)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hp0 : 0 ≤ Real.sqrt (t / (2 * π)) - (ν : ℝ) := by linarith
  have hp1 : Real.sqrt (t / (2 * π)) - (ν : ℝ) ≤ 1 := by linarith
  have hR0 : (0 : ℝ) ≤ (t / (2 * π)) ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg hT0.le _
  have hphase : ‖exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1‖
      ≤ 101 / (4800 * t) :=
    (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)).trans
      (abs_riemannSiegelTheta_sub_leading_le' ht32)
  have hsaddle := contour ht hν hν'
  set S : ℝ := Real.sqrt (t / (2 * π))
  set p : ℝ := S - (ν : ℝ)
  set Y : ℂ := modelIntegral (p : ℂ) (1 / 2)
    - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
      / (S : ℂ)
  -- `‖M(p) - M'''(p)ζ/(96π²)‖ ≤ 11/10 + 610/(96π²·4) ≤ 13/10`
  have hY : ‖Y‖ ≤ 13 / 10 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS0, norm_mul,
      norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      div_div]
    -- `5 · 610 = 3050 ≤ 96π²·4 ≤ 96π²S`
    have hstep : ‖iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)‖
        / (96 * π ^ 2 * S) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
      nlinarith [norm_iteratedDeriv_three_modelIntegral_le' hp0 hp1,
        mul_le_mul_of_nonneg_right (by nlinarith : (9 : ℝ) ≤ π ^ 2) hS0.le, hS4]
    linarith [norm_modelIntegral_le' hp0 hp1]
  -- the model term the splitting produces is `Ψ(p) + C₁(p)/√T`
  have hre : 2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
        * (exp (-((π / 8 : ℝ) * I)) * Y)).re
      = (-1) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) * (correction p + correctionLinear p / S) := by
    rw [Complex.re_ofReal_mul]
    linear_combination ((-1 : ℝ) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ))
      * two_mul_re_exp_mul_modelIntegral_sub_moment_eq p hS0
  rw [← hre]
  refine (abs_hardyZ_sub_mainSum_add_two_mul_re_le hT0 ν hY hphase hsaddle).trans ?_
  rw [show 2 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) * (101 / (4800 * t) * (13 / 10)))
      = 1313 / (24000 * (2 * π)) * (t / (2 * π)) ^ (-(5 / 4) : ℝ) from by
    rw [← rpow_neg_quarter_div_self hT0]
    field_simp
    ring]
  have hcoef : (1313 : ℝ) / (24000 * (2 * π)) ≤ 19 / 2000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef hR0]

theorem phase {t : ℝ}
    (ht : 10000 ≤ t / (2 * π)) {θ' ε : ℝ} (hθ : |riemannSiegelTheta t - θ'| ≤ ε) :
    |Zeta.hardyZ t - mainSumOfPhase θ' t ⌊Real.sqrt (t / (2 * π))⌋₊
        + (-1) ^ (⌊Real.sqrt (t / (2 * π))⌋₊ : ℕ) * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
                  / Real.sqrt (t / (2 * π)))|
      ≤ 1679 / 2000 * (t / (2 * π)) ^ (-(5 / 4) : ℝ)
        + 4 * Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ * ε := by
  have hsharp := exact_phase ht
    (Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))) (Nat.lt_floor_add_one _).le
  have hlip : |mainSum t ⌊Real.sqrt (t / (2 * π))⌋₊
      - mainSumOfPhase θ' t ⌊Real.sqrt (t / (2 * π))⌋₊|
      ≤ 4 * Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ * ε := by
    rw [mainSum_eq_mainSumOfPhase]
    exact (abs_mainSumOfPhase_sub_mainSumOfPhase_le _ _ t _).trans
      (mul_le_mul_of_nonneg_left hθ (by positivity))
  rw [abs_le] at hsharp hlip ⊢
  constructor <;> linarith

theorem approximate {t : ℝ}
    (ht : 10000 ≤ t / (2 * π)) :
    |Zeta.hardyZ t
        - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ⌊Real.sqrt (t / (2 * π))⌋₊
        + (-1) ^ (⌊Real.sqrt (t / (2 * π))⌋₊ : ℕ) * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
                  / Real.sqrt (t / (2 * π)))|
      ≤ 1679 / 2000 * (t / (2 * π)) ^ (-(5 / 4) : ℝ)
        + 1 / 32 * (t / (2 * π)) ^ (-(15 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  refine (phase ht
    (abs_riemannSiegelTheta_sub_approximant_two_le ht0)).trans ?_
  -- `4√ν · 12t^{-4} ≤ 48 T^{1/4}/((2π)^4 T^4) = 48/(2π)^4 · T^{-15/4} ≤ T^{-15/4}/32`
  have hq : Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ ≤ (t / (2 * π)) ^ (1 / 4 : ℝ) := by
    refine (Real.sqrt_le_sqrt (Nat.floor_le (Real.sqrt_nonneg _))).trans ?_
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
    norm_num
  have hpow : (t / (2 * π)) ^ (1 / 4 : ℝ) / (t / (2 * π)) ^ (4 : ℕ)
      = (t / (2 * π)) ^ (-(15 / 4) : ℝ) := by
    rw [← Real.rpow_natCast (t / (2 * π)) 4, ← Real.rpow_sub hT0]
    norm_num
  have ht4 : t ^ 4 = (2 * π) ^ 4 * (t / (2 * π)) ^ 4 := by
    rw [div_pow, mul_div_cancel₀ _ (by positivity : ((2 : ℝ) * π) ^ 4 ≠ 0)]
  have hcoef : (48 : ℝ) / (2 * π) ^ 4 ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.28)
      (by linarith [Real.pi_gt_d2] : (6.28 : ℝ) ≤ 2 * π) 4]
  refine add_le_add le_rfl ?_
  calc 4 * Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ * (12 / t ^ 4)
      ≤ 4 * (t / (2 * π)) ^ (1 / 4 : ℝ) * (12 / t ^ 4) := by gcongr
    _ = 48 / (2 * π) ^ 4 * ((t / (2 * π)) ^ (1 / 4 : ℝ) / (t / (2 * π)) ^ (4 : ℕ)) := by
        rw [ht4]
        field_simp
        ring
    _ = 48 / (2 * π) ^ 4 * (t / (2 * π)) ^ (-(15 / 4) : ℝ) := by rw [hpow]
    _ ≤ 1 / 32 * (t / (2 * π)) ^ (-(15 / 4) : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hT0.le _)

theorem sharper {t : ℝ} (ht : 10000 ≤ t / (2 * π)) :
    |hardyZRemainderRS t| ≤ 21/25 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
  have h : 0 < t/(2*π) := by linarith
  have hbase : 1 ≤ t/(2*π) := by linarith
  have hpow : (t/(2*π))^(-(15/4):ℝ) ≤ (t/(2*π))^(-(5/4):ℝ) / 10000 := by
    refine (Real.rpow_le_rpow_of_exponent_le hbase
      (by norm_num : (-(15/4):ℝ) ≤ -(5/4)-1)).trans ?_
    rw [Real.rpow_sub h,Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg h.le _) (by norm_num) ht
  refine (le_of_eq (congrArg abs ?_)).trans ((approximate ht).trans ?_)
  · ring
  · linarith only [hpow,Real.rpow_nonneg h.le (-(5/4):ℝ)]

#print axioms exact_phase
#print axioms approximate
#print axioms sharper
end Narrow

end
end Zeta.RiemannSiegel

