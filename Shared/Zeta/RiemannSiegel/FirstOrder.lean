/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Zeta.RiemannSiegel.Correction
public import Zeta.RiemannSiegel.Linear
public import Zeta.RiemannSiegel.LinearTail
public import Zeta.RiemannSiegel.Outer
public import Zeta.RiemannSiegel.OuterSharp
public import Zeta.RiemannSiegel.Theta
public import Zeta.RiemannSiegel.ZeroOrder

@[expose] public section

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

private theorem rpow_neg_quarter_div_sqrt {T : ℝ} (hT : 0 < T) :
    T ^ (-(1 / 4) : ℝ) / Real.sqrt T = T ^ (-(3 / 4) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hT]
  norm_num

private theorem rpow_neg_quarter_div_self {T : ℝ} (hT : 0 < T) :
    T ^ (-(1 / 4) : ℝ) / T = T ^ (-(5 / 4) : ℝ) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one T, ← Real.rpow_add hT]
  norm_num

theorem norm_contourIntegral_sub_modelIntegral_le {t : ℝ} (ht : 10 ^ 6 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
        - saddleFactor t ν * modelIntegral ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2)‖
      ≤ 22 * (t / (2 * π)) ^ (-(3 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have hbound : ‖(1 + I) * ∫ w : ℝ, modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖
      ≤ 22 / Real.sqrt (t / (2 * π)) := by
    rw [← integral_add_compl (s := Set.Icc (-splitRadius t) (splitRadius t)) measurableSet_Icc
      (integrable_modelIntegrand_mul_exp_saddleDiscrepancy_sub_one ht0 ν), mul_add]
    exact (norm_add_le _ _).trans ((add_le_add (norm_integral_inner_le ht hν hν')
      (norm_integral_outer_le ht hν hν')).trans_eq (by ring))
  rw [contourIntegral_sub_mul_modelIntegral ht0 ν, norm_mul, norm_saddleFactor ht0 ν]
  refine (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hT0.le _)).trans_eq ?_
  rw [← rpow_neg_quarter_div_sqrt hT0]
  ring

private theorem hardyZ_sub_mainSum_add_two_mul_re_eq {t : ℝ} (ht : 0 < t) (ν : ℕ) (Y : ℂ) :
    Zeta.hardyZ t - mainSum t ν
        + 2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * (exp (-((π / 8 : ℝ) * I)) * Y)).re
      = -2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * ((exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1)
              * (exp (-((π / 8 : ℝ) * I)) * Y))).re
        - 2 * (exp (I * (riemannSiegelTheta t : ℂ))
            * (contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) - saddleFactor t ν * Y)).re := by
  have hexp : exp (I * (riemannSiegelTheta t : ℂ)) * exp (-(I * ((leadingTheta t : ℂ) + π / 8)))
      = exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) * exp (-((π / 8 : ℝ) * I)) := by
    rw [← exp_add, ← exp_add]
    exact congrArg _ (by push_cast; ring)
  have hkey : exp (I * (riemannSiegelTheta t : ℂ)) * (saddleFactor t ν * Y)
      = ((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * (exp (-((π / 8 : ℝ) * I)) * Y)
        + ((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * ((exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1)
              * (exp (-((π / 8 : ℝ) * I)) * Y)) := by
    rw [saddleFactor, show ((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
      = (-1 : ℂ) ^ ν * (((t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) from by push_cast; ring]
    linear_combination ((-1 : ℂ) ^ ν * (((t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * Y) * hexp
  rw [hardyZ_eq_mainSum_sub ht ν,
    show exp (I * (riemannSiegelTheta t : ℂ))
        * contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
      = exp (I * (riemannSiegelTheta t : ℂ)) * (saddleFactor t ν * Y)
        + exp (I * (riemannSiegelTheta t : ℂ))
            * (contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) - saddleFactor t ν * Y) by ring,
    hkey]
  simp only [Complex.add_re]
  ring

private theorem norm_ofReal_neg_one_pow_mul_rpow {t : ℝ} (ht : 0 < t / (2 * π)) (ν : ℕ) :
    ‖((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)‖
      = (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
  simp [abs_of_pos (Real.rpow_pos_of_pos ht _)]

private theorem abs_two_mul_re_phase_swap_le {t : ℝ} (hT0 : 0 < t / (2 * π)) (ν : ℕ) {Y : ℂ}
    {φ B : ℝ} (hY : ‖Y‖ ≤ B)
    (hphase : ‖exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1‖ ≤ φ) :
    |2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
        * ((exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1)
          * (exp (-((π / 8 : ℝ) * I)) * Y))).re|
      ≤ 2 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) * (φ * B)) := by
  have hEY : ‖exp (-((π / 8 : ℝ) * I)) * Y‖ ≤ B := by simpa [Complex.norm_exp] using hY
  rw [abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  rw [norm_mul, norm_mul, norm_ofReal_neg_one_pow_mul_rpow hT0 ν]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hphase hEY (norm_nonneg _)
    ((norm_nonneg _).trans hphase)) (Real.rpow_nonneg hT0.le _)

private theorem abs_two_mul_re_exp_I_mul_le {t R : ℝ} {Z : ℂ} (h : ‖Z‖ ≤ R) :
    |2 * (exp (I * (riemannSiegelTheta t : ℂ)) * Z).re| ≤ 2 * R := by
  rw [abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  simpa [Complex.norm_exp] using h

private theorem abs_hardyZ_sub_mainSum_add_two_mul_re_le {t : ℝ} (hT0 : 0 < t / (2 * π)) (ν : ℕ)
    {Y : ℂ} {φ B R : ℝ} (hY : ‖Y‖ ≤ B)
    (hphase : ‖exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1‖ ≤ φ)
    (hsaddle : ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) - saddleFactor t ν * Y‖ ≤ R) :
    |Zeta.hardyZ t - mainSum t ν
        + 2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * (exp (-((π / 8 : ℝ) * I)) * Y)).re|
      ≤ 2 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) * (φ * B)) + 2 * R := by
  have hb1 := abs_two_mul_re_phase_swap_le hT0 ν hY hphase
  have hb2 := abs_two_mul_re_exp_I_mul_le (t := t) hsaddle
  rw [hardyZ_sub_mainSum_add_two_mul_re_eq
    ((div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0) ν, abs_le]
  rw [abs_le] at hb1 hb2
  constructor <;> linarith

theorem norm_contourIntegral_sub_modelIntegral_sub_moment_le {t : ℝ} (ht : 16 ≤ t / (2 * π))
    {ν : ℕ} (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
        - saddleFactor t ν * (modelIntegral ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2)
            - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2))
                  ((Real.sqrt (t / (2 * π)) - ν : ℝ)) / (96 * (π : ℂ) ^ 2)
                / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ))‖
      ≤ 61 / 20 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have hinner := norm_integral_inner_sub_linear_le ht hν hν'
  have hlin := norm_integral_linear_add_iteratedDeriv_three_modelIntegral_le ht hν hν'
  have houter := norm_integral_outer_le' ht hν hν'
  have hfac := contourIntegral_sub_mul_modelIntegral ht0 ν
  have hFint := integrable_modelIntegrand_mul_exp_saddleDiscrepancy_sub_one ht0 ν
  have hLint := integrable_modelIntegrand_mul_saddleLinear_div
    ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ) ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)
  set S : ℝ := Real.sqrt (t / (2 * π))
  set p : ℝ := S - (ν : ℝ)
  set W : ℝ := sharpSplitRadius t
  set D : ℂ := iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
    / (S : ℂ)
  rw [funext fun w : ℝ ↦ mul_sub (modelIntegrand (p : ℂ) (1 / 2) w)
      (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)
      (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ)),
    integral_sub hFint.integrableOn hLint.integrableOn] at hinner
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
      ≤ 61 / 20 / (t / (2 * π)) := by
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

private theorem two_mul_re_exp_mul_modelIntegral_sub_moment_eq (p : ℝ) {S : ℝ} (hS : 0 < S) :
    2 * (exp (-((π / 8 : ℝ) * I))
        * (modelIntegral (p : ℂ) (1 / 2)
            - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
              / (S : ℂ))).re
      = correction p + correctionLinear p / S := by
  have hSC : ((S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
  have hsplit : exp (-((π / 8 : ℝ) * I))
      * (modelIntegral (p : ℂ) (1 / 2)
          - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
            / (S : ℂ))
      = exp (-((π / 8 : ℝ) * I)) * modelIntegral (p : ℂ) (1 / 2)
        + ((-(1 / (96 * π ^ 2 * S)) : ℝ) : ℂ)
            * (exp (-((π / 8 : ℝ) * I))
                * iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)) := by
    push_cast
    field_simp
    ring
  rw [correctionLinear_eq, iteratedDeriv_three_correction p, hsplit, Complex.add_re,
    Complex.re_ofReal_mul, correction]
  field_simp

theorem abs_hardyZ_sub_mainSum_sub_correction_sub_correctionLinear_le {t : ℝ}
    (ht : 16 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    |Zeta.hardyZ t - mainSum t ν
        + (-1) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ν)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ν) / Real.sqrt (t / (2 * π)))|
      ≤ 25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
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
  have hsaddle := norm_contourIntegral_sub_modelIntegral_sub_moment_le ht hν hν'
  set S : ℝ := Real.sqrt (t / (2 * π))
  set p : ℝ := S - (ν : ℝ)
  set Y : ℂ := modelIntegral (p : ℂ) (1 / 2)
    - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
      / (S : ℂ)
  have hY : ‖Y‖ ≤ 13 / 10 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS0, norm_mul,
      norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      div_div]
    have hstep : ‖iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)‖
        / (96 * π ^ 2 * S) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
      nlinarith [norm_iteratedDeriv_three_modelIntegral_le' hp0 hp1,
        mul_le_mul_of_nonneg_right (by nlinarith : (9 : ℝ) ≤ π ^ 2) hS0.le, hS4]
    linarith [norm_modelIntegral_le' hp0 hp1]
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
  have hcoef : (1313 : ℝ) / (24000 * (2 * π)) ≤ 1 / 50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef hR0]

theorem abs_hardyZ_sub_mainSum_sub_correction_le {t : ℝ} (ht : 16 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    |Zeta.hardyZ t - mainSum t ν
        + (-1) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * correction (Real.sqrt (t / (2 * π)) - ν)|
      ≤ 13 / 10 * (t / (2 * π)) ^ (-(3 / 4) : ℝ) + 25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have hS0 : (0 : ℝ) < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  have hp0 : 0 ≤ Real.sqrt (t / (2 * π)) - (ν : ℝ) := by linarith
  have hp1 : Real.sqrt (t / (2 * π)) - (ν : ℝ) ≤ 1 := by linarith
  have hdrop : |(-1 : ℝ) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
        * (correctionLinear (Real.sqrt (t / (2 * π)) - ν) / Real.sqrt (t / (2 * π)))|
      ≤ 13 / 10 * (t / (2 * π)) ^ (-(3 / 4) : ℝ) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hT0 _), abs_div, abs_of_pos hS0,
      ← rpow_neg_quarter_div_sqrt hT0,
      show (13 : ℝ) / 10 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) / Real.sqrt (t / (2 * π)))
        = (t / (2 * π)) ^ (-(1 / 4) : ℝ) * (13 / 10 / Real.sqrt (t / (2 * π))) by ring]
    gcongr
    exact abs_correctionLinear_le hp0 hp1
  have hsharp := abs_hardyZ_sub_mainSum_sub_correction_sub_correctionLinear_le ht hν hν'
  rw [abs_le] at hsharp hdrop ⊢
  constructor <;> linarith

theorem abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le {t : ℝ}
    (ht : 16 ≤ t / (2 * π)) {θ' ε : ℝ} (hθ : |riemannSiegelTheta t - θ'| ≤ ε) :
    |Zeta.hardyZ t - mainSumOfPhase θ' t ⌊Real.sqrt (t / (2 * π))⌋₊
        + (-1) ^ (⌊Real.sqrt (t / (2 * π))⌋₊ : ℕ) * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
                  / Real.sqrt (t / (2 * π)))|
      ≤ 25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ)
        + 4 * Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ * ε := by
  have hsharp := abs_hardyZ_sub_mainSum_sub_correction_sub_correctionLinear_le ht
    (Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))) (Nat.lt_floor_add_one _).le
  have hlip : |mainSum t ⌊Real.sqrt (t / (2 * π))⌋₊
      - mainSumOfPhase θ' t ⌊Real.sqrt (t / (2 * π))⌋₊|
      ≤ 4 * Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ * ε := by
    rw [mainSum_eq_mainSumOfPhase]
    exact (abs_mainSumOfPhase_sub_mainSumOfPhase_le _ _ t _).trans
      (mul_le_mul_of_nonneg_left hθ (by positivity))
  rw [abs_le] at hsharp hlip ⊢
  constructor <;> linarith

theorem abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le' {t : ℝ}
    (ht : 16 ≤ t / (2 * π)) :
    |Zeta.hardyZ t
        - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ⌊Real.sqrt (t / (2 * π))⌋₊
        + (-1) ^ (⌊Real.sqrt (t / (2 * π))⌋₊ : ℕ) * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
                  / Real.sqrt (t / (2 * π)))|
      ≤ 25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ)
        + 1 / 32 * (t / (2 * π)) ^ (-(15 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  refine (abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le ht
    (abs_riemannSiegelTheta_sub_approximant_two_le ht0)).trans ?_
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

end Zeta.RiemannSiegel

open Zeta.RiemannSiegel

theorem abs_hardyZRemainderRS_le {t : ℝ} (ht : 16 ≤ t / (2 * π)) :
    |hardyZRemainderRS t| ≤ hardyZErrorBoundRS t := by
  refine (le_of_eq (congrArg abs ?_)).trans
    (abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le' ht)
  ring

theorem abs_hardyZRemainderRS₀_le {t : ℝ} (ht : 16 ≤ t / (2 * π)) :
    |hardyZRemainderRS₀ t| ≤ hardyZErrorBoundRS₀ t := by
  have hT : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  set T := t / (2 * π) with hTdef
  set ν := ⌊Real.sqrt T⌋₊ with hνdef
  set p := Real.sqrt T - (ν : ℝ) with hpdef
  have hp0 : 0 ≤ p := sub_nonneg.2 (Nat.floor_le (Real.sqrt_nonneg T))
  have hp1 : p ≤ 1 := by
    have := Nat.lt_floor_add_one (Real.sqrt T)
    rw [hpdef]; linarith
  have hsplit : hardyZRemainderRS₀ t
      = hardyZRemainderRS t
        - (-1) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T) := by
    simp only [hardyZRemainderRS₀, hardyZRemainderRS, hardyZApproximantRS₀, hardyZApproximantRS,
      ← hTdef, ← hνdef, ← hpdef]
    ring
  have hsqrtT : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  have hdrop : |(-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T)|
      ≤ 13 / 10 * T ^ (-(3 / 4) : ℝ) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hT _), abs_of_pos (Real.sqrt_pos.2 hT), hsqrtT]
    have hpos : (0 : ℝ) < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT _
    calc T ^ (-(1 / 4) : ℝ) * (|correctionLinear p| / T ^ (1 / 2 : ℝ))
        ≤ T ^ (-(1 / 4) : ℝ) * (13 / 10 / T ^ (1 / 2 : ℝ)) := by
          gcongr
          exact abs_correctionLinear_le hp0 hp1
      _ = 13 / 10 * (T ^ (-(1 / 4) : ℝ) / T ^ (1 / 2 : ℝ)) := by ring
      _ = 13 / 10 * T ^ (-(3 / 4) : ℝ) := by rw [← Real.rpow_sub hT]; norm_num
  calc |hardyZRemainderRS₀ t|
      = |hardyZRemainderRS t
          + -((-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T))| := by
        rw [hsplit, sub_eq_add_neg]
    _ ≤ |hardyZRemainderRS t|
          + |(-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T)| := by
        rw [← abs_neg ((-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T))]
        exact abs_add_le _ _
    _ ≤ hardyZErrorBoundRS t + 13 / 10 * T ^ (-(3 / 4) : ℝ) :=
        add_le_add (abs_hardyZRemainderRS_le ht) hdrop
