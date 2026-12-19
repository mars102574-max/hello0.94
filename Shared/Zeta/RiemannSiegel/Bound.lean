/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Zeta.Analysis.SpecialFunctions.Gaussian
public import Zeta.RiemannSiegel.Integral
public import Zeta.RiemannSiegel.Phase

@[expose] public section

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

theorem abs_sub_sq_le {T S a : ℝ} (hTS : S ^ 2 = T) (h0 : 0 ≤ S + a) (h1 : S - 1 / 2 ≤ a)
    (h2 : a ≤ S + 1 / 2) : |T - a ^ 2| ≤ a + 1 / 4 := by
  rw [← hTS, show S ^ 2 - a ^ 2 = (S - a) * (S + a) by ring, abs_mul, abs_of_nonneg h0]
  calc |S - a| * (S + a) ≤ 1 / 2 * (S + a) := by
        gcongr
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ ≤ a + 1 / 4 := by linarith

theorem rpow_neg_half_le_mul_rpow_neg_quarter {T a c : ℝ} (ha : 0 < a) (hT : 0 < T) (hc : 0 < c)
    (h : T ≤ c ^ 4 * a ^ 2) : a ^ (-(1 / 2) : ℝ) ≤ c * T ^ (-(1 / 4) : ℝ) := by
  have key : T ^ (1 / 4 : ℝ) ≤ c * a ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow hT.le h (by norm_num)).trans_eq <| by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c 4,
        ← Real.rpow_natCast a 2, ← Real.rpow_mul hc.le, ← Real.rpow_mul ha.le]
      norm_num
  rw [Real.rpow_neg ha.le, Real.rpow_neg hT.le, inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hT _)]
  linarith

theorem norm_mul_sub_one_le (A E : ℂ) : ‖A * (E - 1)‖ ≤ ‖A * E‖ + ‖A‖ := by
  rw [mul_sub, mul_one]
  exact norm_sub_le _ _

private theorem norm_line_rpow_neg_half_le {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    ‖line a w‖ ^ (-(1 / 2) : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hlb : (0 : ℝ) < a / Real.sqrt 2 := by positivity
  have hxlb : a / Real.sqrt 2 ≤ ‖line a w‖ := norm_line_ge a w
  rw [show 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) = (a / Real.sqrt 2) ^ (-(1 / 2) : ℝ) by
    rw [Real.div_rpow ha0.le hs2.le, Real.rpow_neg hs2.le,
      show Real.sqrt 2 ^ (1 / 2 : ℝ) = 2 ^ (1 / 4 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
      div_inv_eq_mul]
    ring]
  exact Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num) (Set.mem_Ioi.2 hlb)
    (Set.mem_Ioi.2 (hlb.trans_le hxlb)) hxlb

theorem norm_contourIntegrand_le {t a : ℝ} {n : ℤ} (ht : 0 ≤ t) (ha : a = n + 1 / 2) (ha0 : 0 < a)
    (hT : t / (2 * π) ≤ 2 * a ^ 2) (w : ℝ) :
    ‖contourIntegrand (1 / 2 + t * I) a w‖
      ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) / Real.sqrt 2 *
        Real.exp (-(π * w ^ 2) + 2 * π * |t / (2 * π) - a ^ 2| / a * |w|) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsinlb : Real.sqrt 2 / 2 ≤ ‖sin ((π : ℂ) * line a w)‖ := norm_sin_pi_mul_line_ge ha w
  have hpow := norm_line_rpow_neg_half_le ha0 w
  have hph : Real.exp (phase t a w)
      ≤ Real.exp (-(π * w ^ 2) + 2 * π * |t / (2 * π) - a ^ 2| / a * |w|) :=
    Real.exp_le_exp.2 (phase_le ht ha0 hT w)
  rw [norm_contourIntegrand, norm_slantCpow_mul_exp_eq_phase ha0.ne' t w, div_mul_eq_mul_div]
  gcongr
  linarith

theorem norm_contourIntegrand_le' {t a : ℝ} (ha0 : 0 < a) {w : ℝ} (hw : 1 ≤ |w|) :
    ‖contourIntegrand (1 / 2 + t * I) a w‖
      ≤ 100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ))
        * Real.exp (phase t a w - π * |w|) := by
  have hE : (0 : ℝ) < Real.exp (π * |w|) := Real.exp_pos _
  have hsin : 99 / 200 * Real.exp (π * |w|) ≤ ‖sin ((π : ℂ) * line a w)‖ :=
    mul_exp_le_norm_sin_pi_mul_line a hw
  have hpow := norm_line_rpow_neg_half_le ha0 w
  have hEp : (0 : ℝ) < Real.exp (phase t a w) := Real.exp_pos _
  have hsin2 : (0 : ℝ) < 2 * ‖sin ((π : ℂ) * line a w)‖ := by nlinarith
  have hK0 : (0 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg ha0.le _)
  rw [norm_contourIntegrand, norm_slantCpow_mul_exp_eq_phase ha0.ne' t w, div_le_iff₀ hsin2,
    Real.exp_sub]
  calc ‖line a w‖ ^ (-(1 / 2) : ℝ) * Real.exp (phase t a w)
      ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) * Real.exp (phase t a w) :=
        mul_le_mul_of_nonneg_right hpow hEp.le
    _ = 100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ))
          * (Real.exp (phase t a w) / Real.exp (π * |w|)) * (99 / 100 * Real.exp (π * |w|)) := by
        field_simp
    _ ≤ 100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ))
          * (Real.exp (phase t a w) / Real.exp (π * |w|))
          * (2 * ‖sin ((π : ℂ) * line a w)‖) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))

theorem norm_contourIntegral_le {t a : ℝ} {n : ℤ} (ht : 0 ≤ t) (ha : a = n + 1 / 2) (ha0 : 0 < a)
    (hT : t / (2 * π) ≤ 2 * a ^ 2) :
    ‖contourIntegral (1 / 2 + t * I) a‖
      ≤ 2 ^ (5 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) *
        Real.exp ((2 * π * |t / (2 * π) - a ^ 2| / a) ^ 2 / (4 * π)) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  set B := 2 * π * |t / (2 * π) - a ^ 2| / a
  set K := 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) / Real.sqrt 2 with hKdef
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hint := integrable_contourIntegrand (1 / 2 + (t : ℂ) * I) ha0 (by positivity)
    (norm_sin_pi_mul_line_ge ha)
  have hbody : ∫ w : ℝ, ‖contourIntegrand (1 / 2 + t * I) a w‖
      ≤ K * (2 * Real.exp (B ^ 2 / (4 * π))) := by
    calc ∫ w : ℝ, ‖contourIntegrand (1 / 2 + t * I) a w‖
        ≤ ∫ w : ℝ, K * Real.exp (-(π * w ^ 2) + B * |w|) :=
          integral_mono hint.norm ((integrable_exp_neg_pi_mul_sq_add_mul_abs B).const_mul K)
            fun w ↦ norm_contourIntegrand_le ht ha ha0 hT w
      _ = K * ∫ w : ℝ, Real.exp (-(π * w ^ 2) + B * |w|) := integral_const_mul K _
      _ ≤ K * (2 * Real.exp (B ^ 2 / (4 * π))) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_pi_mul_sq_add_mul_abs_le B) hK0
  have hconst : Real.sqrt 2 * (K * 2) = 2 ^ (5 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) := by
    rw [hKdef, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    field_simp
  calc ‖contourIntegral (1 / 2 + t * I) a‖
      ≤ Real.sqrt 2 * ∫ w : ℝ, ‖contourIntegrand (1 / 2 + t * I) a w‖ := by
        rw [contourIntegral]; exact norm_one_add_I_mul_integral_le _
    _ ≤ Real.sqrt 2 * (K * (2 * Real.exp (B ^ 2 / (4 * π)))) :=
        mul_le_mul_of_nonneg_left hbody hs2.le
    _ = 2 ^ (5 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) * Real.exp (B ^ 2 / (4 * π)) := by
        rw [← hconst]; ring

private theorem exp_three_point_six_le : Real.exp 3.60643 ≤ 37.12 := by
  have hexp4 : Real.exp 4 ≤ 54.5981501 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4).trans (by norm_num)
  have hq : (1.4710186 : ℝ) ≤ Real.exp 0.39357 := by
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.39357)]
  have hsplit : Real.exp 3.60643 * Real.exp 0.39357 = Real.exp 4 := by
    rw [← Real.exp_add]; norm_num
  linarith [mul_nonneg (Real.exp_pos (3.60643 : ℝ)).le (sub_nonneg.2 hq)]

private theorem two_rpow_five_div_four_le : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 2.379 := by
  rw [show (2 : ℝ) ^ (5 / 4 : ℝ) = 2 * Real.sqrt (Real.sqrt 2) by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (5 / 4 : ℝ) = 1 + 1 / 2 * (1 / 2) by norm_num, Real.rpow_add two_pos, Real.rpow_one]]
  have hs : Real.sqrt (Real.sqrt 2) ≤ 1.1895 :=
    (Real.sqrt_le_left (by norm_num)).2 ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
  linarith

private theorem two_mul_pi_rpow_one_div_four_le : (2 * π : ℝ) ^ (1 / 4 : ℝ) ≤ 1.5833 := by
  rw [show (2 * π : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (2 * π)) by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
    norm_num]
  exact (Real.sqrt_le_left (by norm_num)).2
    ((Real.sqrt_le_left (by norm_num)).2 (by nlinarith [Real.pi_lt_d6]))

theorem norm_contourIntegral_le_ninetyFive {t a : ℝ} {n : ℤ} (ht : 32 * π ≤ t) (ha : a = n + 1 / 2)
    (hn : (n : ℝ) ≤ Real.sqrt (t / (2 * π))) (hn' : Real.sqrt (t / (2 * π)) < n + 1) :
    ‖contourIntegral (1 / 2 + t * I) a‖ ≤ 95 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
  have hpi := Real.pi_pos
  have ht0 : (0 : ℝ) ≤ t := by nlinarith
  have hT0 : (0 : ℝ) ≤ t / (2 * π) := by positivity
  have hT16 : (16 : ℝ) ≤ t / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  set S := Real.sqrt (t / (2 * π)) with hSdef
  have hS0 : (0 : ℝ) ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = t / (2 * π) := Real.sq_sqrt hT0
  have hS4 : (4 : ℝ) ≤ S := by nlinarith
  have haS : S - 1 / 2 ≤ a := by rw [ha]; linarith
  have haS' : a ≤ S + 1 / 2 := by rw [ha]; linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have ha35 : (7 : ℝ) / 2 ≤ a := by linarith
  have hTle : t / (2 * π) ≤ 2 * a ^ 2 := by nlinarith
  have habs : |t / (2 * π) - a ^ 2| ≤ a + 1 / 4 := abs_sub_sq_le hSsq (by linarith) haS haS'
  have hB0 : (0 : ℝ) ≤ 2 * π * |t / (2 * π) - a ^ 2| / a := by positivity
  have hB : 2 * π * |t / (2 * π) - a ^ 2| / a ≤ 15 * π / 7 := by
    rw [div_le_iff₀ ha0]
    nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ 2 * π),
      mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ a - 7 / 2)]
  have hBsq : (2 * π * |t / (2 * π) - a ^ 2| / a) ^ 2 / (4 * π) ≤ 3.60643 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hB, hB0, Real.pi_lt_d6, mul_nonneg hpi.le
      (by linarith [Real.pi_lt_d6] : (0 : ℝ) ≤ 3.141593 - π)]
  have hexp : Real.exp ((2 * π * |t / (2 * π) - a ^ 2| / a) ^ 2 / (4 * π)) ≤ 37.12 :=
    (Real.exp_le_exp.2 hBsq).trans exp_three_point_six_le
  have hrpow : a ^ (-(1 / 2) : ℝ) ≤ 1.07 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) :=
    rpow_neg_half_le_mul_rpow_neg_quarter ha0 (by linarith) (by norm_num) (by nlinarith)
  refine (norm_contourIntegral_le ht0 ha ha0 hTle).trans ?_
  have hTpow : (0 : ℝ) ≤ (t / (2 * π)) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hT0 _
  calc 2 ^ (5 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) *
        Real.exp ((2 * π * |t / (2 * π) - a ^ 2| / a) ^ 2 / (4 * π))
      ≤ 2.379 * (1.07 * (t / (2 * π)) ^ (-(1 / 4) : ℝ)) * 37.12 :=
        mul_le_mul (mul_le_mul two_rpow_five_div_four_le hrpow (by positivity) (by norm_num)) hexp
          (Real.exp_pos _).le (by positivity)
    _ ≤ 95 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by linarith

theorem norm_contourIntegral_le_hundredFiftyOne {t a : ℝ} {n : ℤ} (ht : 32 * π ≤ t)
    (ha : a = n + 1 / 2) (hn : (n : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hn' : Real.sqrt (t / (2 * π)) < n + 1) :
    ‖contourIntegral (1 / 2 + t * I) a‖ ≤ 151 * t ^ (-(1 / 4) : ℝ) := by
  have hpi := Real.pi_pos
  have ht0 : (0 : ℝ) < t := by nlinarith
  refine (norm_contourIntegral_le_ninetyFive ht ha hn hn').trans ?_
  have hsplit : (t / (2 * π)) ^ (-(1 / 4) : ℝ)
      = t ^ (-(1 / 4) : ℝ) * (2 * π) ^ (1 / 4 : ℝ) := by
    rw [Real.div_rpow ht0.le (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π),
      div_inv_eq_mul]
  have h0 : (0 : ℝ) ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht0.le _
  rw [hsplit]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 two_mul_pi_rpow_one_div_four_le)]

end Zeta.RiemannSiegel
