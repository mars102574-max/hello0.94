module

public import Psi094.RS.Bells

/-! Two Gaussian widths for the exponential of the discrepancy. The
pointwise bounds are joined by addition, so no indicator is needed. -/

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

variable {a Y u D : ℝ}

theorem center_exp (ha : a^2 ≤ 1/4) (he : Y^2 = 2*u^2 + a^2/2)
    (hd : D ≤ 16/1000 + 66/1000*Y^2) :
    Real.exp (2*π*a^2 - 2*π*Y^2 + D) ≤ 23/10 * Real.exp (-12*u^2) := by
  have hπ := Real.pi_gt_d4
  have h : 2*π*a^2 - 2*π*Y^2 + D ≤ π/4 + 1/40 + (-12*u^2) := by
    rw [he] at hd ⊢
    linarith only [mul_le_mul_of_nonneg_left ha Real.pi_pos.le,ha,hd,sq_nonneg u,
      mul_le_mul_of_nonneg_right hπ.le (sq_nonneg u)]
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_add,Real.exp_add]
  have h1 := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/40) (by norm_num)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul Real.exp_pi_div_four_le h1
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num)) (Real.exp_pos _).le

theorem outer_exp (ha : a^2 ≤ 1/4) (he : Y^2 = 2*u^2 + a^2/2) (hy : 3 < Y)
    (hd : D ≤ 1/2 + (2*π/3)*Y^2) :
    Real.exp (2*π*a^2 - 2*π*Y^2 + D) ≤ 1/4000 * Real.exp (-6*u^2) := by
  have hu : 71/16 ≤ u^2 := by nlinarith only [ha,he,hy]
  have h : 2*π*a^2 - 2*π*Y^2 + D ≤ 1/2 + π/3 + (-10) + (-6*u^2) := by
    rw [he] at hd ⊢
    linarith only [mul_le_mul_of_nonneg_left ha Real.pi_pos.le,hd,hu,
      mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (sq_nonneg u)]
  have h1 : 18800 ≤ Real.exp 10 := by
    rw [show Real.exp 10 = (Real.exp 1)^10 by rw [← Real.exp_nat_mul];norm_num]
    exact le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
        (by linarith [Real.exp_one_gt_d9] : (27:ℝ)/10 ≤ Real.exp 1) 10)
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_neg,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  rw [div_le_iff₀ (Real.exp_pos _)]
  linarith only [h1,Real.exp_half_add_pi_div_three_le]

theorem small_part (ha : a^2 ≤ 1/4) (he : Y^2 = 2*u^2+a^2/2)
    (hd : D ≤ 16/1000+66/1000*Y^2) :
    Real.exp (2*π*a^2 - 2*π*Y^2 + D) * envelope Y ≤ weight u := by
  unfold weight bell
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num)
    (mul_nonneg (Real.exp_nonneg _) (poly_nonneg _)))
  rw [← mul_assoc]
  exact mul_le_mul (center_exp ha he hd) (envelope_le (by linarith))
    (by unfold envelope; positivity) (by positivity)

theorem large_part (ha : a^2 ≤ 1/4) (he : Y^2 = 2*u^2+a^2/2) (hy : 3 < Y)
    (hd : D ≤ 1/2+(2*π/3)*Y^2) :
    Real.exp (2*π*a^2 - 2*π*Y^2 + D) * (4*envelope Y) ≤ weight u := by
  unfold weight bell
  refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
    (mul_nonneg (Real.exp_nonneg _) (poly_nonneg _))) ?_
  exact (mul_le_mul (outer_exp ha he hy hd)
    (mul_le_mul_of_nonneg_left (envelope_le (by linarith : Y^2 ≤ 2*u^2+1/8))
      (by norm_num : (0:ℝ) ≤ 4)) (by unfold envelope; positivity) (by positivity)).trans_eq (by ring)

#print axioms small_part
#print axioms large_part
end Narrow

end
end Zeta.RiemannSiegel
