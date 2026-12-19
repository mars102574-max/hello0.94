module

public import Psi094.RS.Center
public import Psi094.RS.Shape

/-! A bound for the exponential remainder after subtracting the linear model.
The factor S² is the same throughout the inner integration range. -/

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

theorem residue (z l : ℂ) :
    ‖exp z - 1 - l‖ ≤ Real.exp ‖z‖ * (‖z-l‖ + ‖z‖^2/2) := by
  have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
  rw [show exp z-1-l = z-l+(exp z-1-z) by ring]
  exact (norm_add_le _ _).trans
    ((add_le_add (le_mul_of_one_le_left (norm_nonneg _) he)
      (Complex.norm_exp_sub_one_sub_id_le' _)).trans_eq (by ring))

theorem lens {a u Y S : ℝ} {z l v : ℂ} (hs : 100 ≤ S)
    (hy : 0 ≤ Y) (ha : a^2 ≤ 1/4) (he : Y^2 = 2*u^2 + a^2/2)
    (hv : ‖v‖ ≤ Real.exp (2*π*a^2) * Real.exp (-(2*π)*Y^2) / Real.sqrt 2)
    (hl : ‖l‖ ≤ (Y/2+2*π/3*Y^3)/S)
    (hc : Y ≤ 3 → ‖z-l‖ ≤ (26/100*Y^2 + 52/100*π*Y^4)/S^2)
    (hg : ‖z-l‖ ≤ (1/2*Y^2 + π*Y^4)/S^2)
    (hd : ‖z‖ ≤ (Y+4*π/3*Y^3)/S)
    (hb : ‖z‖ ≤ 1/2+2*π/3*Y^2) :
    ‖v * (exp z - 1 - l)‖ ≤ (1/(Real.sqrt 2*S^2)) * weight u := by
  have hS : 0 < S := by linarith
  have key : Real.exp (2*π*a^2 - 2*π*Y^2 + ‖z‖) * (‖z-l‖ + ‖z‖^2/2)
      ≤ weight u / S^2 := by
    by_cases h : Y ≤ 3
    · have hz : ‖z‖ ≤ ‖z-l‖ + (Y/2 + 2*π/3*Y^3)/S :=
        (norm_le_norm_sub_add z l).trans (add_le_add le_rfl hl)
      have h1 := center_D hs hy h (hc h) hz
      refine (mul_le_mul_of_nonneg_left (center_sum hS (norm_nonneg _) (hc h) h1)
        (Real.exp_nonneg _)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (small_part ha he (center_D_small hs h h1)) (sq_nonneg _)
    · refine (mul_le_mul_of_nonneg_left (outer_sum hS hy (norm_nonneg _) hg hd)
        (Real.exp_nonneg _)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (large_part ha he (not_le.mp h) hb) (sq_nonneg _)
  rw [norm_mul]
  refine (mul_le_mul hv (residue z l) (norm_nonneg _) (by positivity)).trans ?_
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add,Real.exp_add] at key
  convert div_le_div_of_nonneg_right key (Real.sqrt_nonneg 2) using 1 <;> ring

#print axioms lens
end Narrow

end
end Zeta.RiemannSiegel

