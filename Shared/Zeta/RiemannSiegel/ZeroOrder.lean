/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Zeta.Analysis.Complex.Cpow
public import Zeta.Analysis.SpecialFunctions.Sqrt
public import Zeta.RiemannSiegel.Defs
public import Zeta.RiemannSiegel.Bound
public import Zeta.RiemannSiegel.Shift
public import Zeta.RiemannSiegel.Siegel
public import Zeta.Zeros.HardyZ

@[expose] public section

open Complex

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def mainSum (t : ℝ) (ν : ℕ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 ν, Real.cos (riemannSiegelTheta t - t * Real.log n) / Real.sqrt n

theorem mainSum_eq_two_re_exp_mul_contourIntegral_sub (t : ℝ) (ν : ℕ) :
    mainSum t ν
      = 2 * (exp (I * riemannSiegelTheta t) *
          contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)).re
        - 2 * (exp (I * riemannSiegelTheta t) * contourIntegral (1 / 2 + t * I) (1 / 2)).re := by
  have hsum : (exp (I * (riemannSiegelTheta t : ℂ)) *
        ∑ n ∈ Finset.Icc 1 ν, (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))).re
      = ∑ n ∈ Finset.Icc 1 ν, Real.cos (riemannSiegelTheta t - t * Real.log n) / Real.sqrt n := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    rw [← Complex.ofReal_natCast n]
    exact Complex.re_exp_mul_I_mul_cpow_neg hn0 t (riemannSiegelTheta t)
  rw [mainSum, ← hsum, sum_cpow_neg_eq_contourIntegral_sub_contourIntegral, mul_sub,
    Complex.sub_re]
  ring

theorem hardyZ_eq_mainSum_sub {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    Zeta.hardyZ t = mainSum t ν
      - 2 * (exp (I * riemannSiegelTheta t) *
          contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)).re := by
  set θ : ℝ := riemannSiegelTheta t with hθ
  set J : ℂ := contourIntegral (1 / 2 + t * I) (1 / 2)
  have hphase : exp (I * (θ : ℂ)) * (exp (-(2 * (θ : ℂ)) * I) * (starRingEnd ℂ) J)
      = (starRingEnd ℂ) (exp (I * (θ : ℂ)) * J) := by
    rw [map_mul, ← Complex.exp_conj, ← mul_assoc, ← exp_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, show I * (θ : ℂ) + -(2 * (θ : ℂ)) * I = -I * (θ : ℂ) by ring]
  have hkey : Zeta.hardyZ t = -(2 * (exp (I * (θ : ℂ)) * J).re) := by
    rw [Zeta.hardyZ, ← hθ, show (1 / 2 + I * (t : ℂ)) = 1 / 2 + (t : ℂ) * I by ring,
      riemannZeta_eq_neg_contourIntegral_sub ht, mul_sub, mul_neg, hphase,
      show -(exp (I * (θ : ℂ)) * J) - (starRingEnd ℂ) (exp (I * (θ : ℂ)) * J)
        = -(exp (I * (θ : ℂ)) * J + (starRingEnd ℂ) (exp (I * (θ : ℂ)) * J)) by ring,
      Complex.add_conj]
    simp
  rw [mainSum_eq_two_re_exp_mul_contourIntegral_sub, hkey]
  ring

theorem abs_hardyZ_sub_mainSum_le_two_mul_norm {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    |Zeta.hardyZ t - mainSum t ν| ≤ 2 * ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)‖ := by
  rw [hardyZ_eq_mainSum_sub ht ν, sub_sub_cancel_left, abs_neg, abs_mul, abs_two]
  gcongr
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, mul_comm I ((riemannSiegelTheta t : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

theorem abs_hardyZ_sub_mainSum_le_hundredNinety {t : ℝ} (ht : 32 * π ≤ t) :
    |Zeta.hardyZ t - mainSum t ⌊Real.sqrt (t / (2 * π))⌋₊|
      ≤ 190 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set ν : ℕ := ⌊Real.sqrt (t / (2 * π))⌋₊
  have hbound : ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)‖
      ≤ 95 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
    refine norm_contourIntegral_le_ninetyFive ht (n := (ν : ℤ)) (by push_cast; ring) ?_ ?_
    · exact_mod_cast Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))
    · exact_mod_cast Nat.lt_floor_add_one (Real.sqrt (t / (2 * π)))
  linarith [abs_hardyZ_sub_mainSum_le_two_mul_norm ht0 ν]

theorem abs_hardyZ_sub_mainSum_le_threeHundredTwo {t : ℝ} (ht : 32 * π ≤ t) :
    |Zeta.hardyZ t - mainSum t ⌊Real.sqrt (t / (2 * π))⌋₊| ≤ 302 * t ^ (-(1 / 4) : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set ν : ℕ := ⌊Real.sqrt (t / (2 * π))⌋₊
  have hbound : ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)‖
      ≤ 151 * t ^ (-(1 / 4) : ℝ) := by
    refine norm_contourIntegral_le_hundredFiftyOne ht (n := (ν : ℤ)) (by push_cast; ring) ?_ ?_
    · exact_mod_cast Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))
    · exact_mod_cast Nat.lt_floor_add_one (Real.sqrt (t / (2 * π)))
  linarith [abs_hardyZ_sub_mainSum_le_two_mul_norm ht0 ν]

theorem mainSum_eq_mainSumOfPhase (t : ℝ) (ν : ℕ) :
    mainSum t ν = mainSumOfPhase (riemannSiegelTheta t) t ν := rfl

theorem abs_mainSumOfPhase_sub_mainSumOfPhase_le (θ₁ θ₂ t : ℝ) (ν : ℕ) :
    |mainSumOfPhase θ₁ t ν - mainSumOfPhase θ₂ t ν| ≤ 4 * Real.sqrt ν * |θ₁ - θ₂| := by
  have hterm : ∀ n ∈ Finset.Icc 1 ν,
      |Real.cos (θ₁ - t * Real.log n) / Real.sqrt n
        - Real.cos (θ₂ - t * Real.log n) / Real.sqrt n| ≤ |θ₁ - θ₂| * (1 / Real.sqrt n) := by
    intro n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (Finset.mem_Icc.1 hn).1)
    rw [div_sub_div_same, abs_div, abs_of_pos hs, mul_one_div]
    gcongr ?_ / _
    simpa using Real.abs_cos_sub_cos_le (θ₁ - t * Real.log n) (θ₂ - t * Real.log n)
  calc |mainSumOfPhase θ₁ t ν - mainSumOfPhase θ₂ t ν|
      = 2 * |∑ n ∈ Finset.Icc 1 ν, (Real.cos (θ₁ - t * Real.log n) / Real.sqrt n
              - Real.cos (θ₂ - t * Real.log n) / Real.sqrt n)| := by
        rw [mainSumOfPhase, mainSumOfPhase, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_two]
    _ ≤ 2 * ∑ n ∈ Finset.Icc 1 ν, |θ₁ - θ₂| * (1 / Real.sqrt n) := by
        gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = 2 * (|θ₁ - θ₂| * ∑ n ∈ Finset.Icc 1 ν, 1 / Real.sqrt n) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (|θ₁ - θ₂| * (2 * Real.sqrt ν)) := by gcongr; exact Real.sum_one_div_sqrt_le ν
    _ = 4 * Real.sqrt ν * |θ₁ - θ₂| := by ring

end Zeta.RiemannSiegel
