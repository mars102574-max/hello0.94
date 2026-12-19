module

public import Psi094.RS.Weights

/-! Algebraic estimates for the two pieces of the exponential remainder.
Here E bounds the discrepancy minus its linear term and D is its modulus. -/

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

variable {D E S Y : ℝ}

theorem center_D (hs : 100 ≤ S) (hy : 0 ≤ Y) (h3 : Y ≤ 3)
    (he : E ≤ (26/100*Y^2 + 52/100*π*Y^4)/S^2)
    (hl : D ≤ E + (Y/2 + 2*π/3 * Y^3)/S) :
    D ≤ (52/100*Y + 11/5*Y^3)/S := by
  have hs0 : 0 < S := by linarith
  have hy' : Y ≤ 3/100*S := by linarith
  have hq : E ≤ (1/100*Y + 5/100*Y^3)/S := by
    refine he.trans ?_
    rw [div_le_div_iff₀ (by positivity) hs0]
    rw [pow_two S, ← mul_assoc _ S S]
    apply mul_le_mul_of_nonneg_right _ hs0.le
    have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (show 0 ≤ Y^4 by positivity)
    have a := mul_le_mul_of_nonneg_right hy' hy
    have b := mul_le_mul_of_nonneg_right hy' (show 0 ≤ Y^3 by positivity)
    linarith only [hπ,a,b,mul_nonneg hy hs0.le,mul_nonneg (pow_nonneg hy 3) hs0.le]
  refine hl.trans ((add_le_add hq le_rfl).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [hy, pow_nonneg hy 3,
      mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (pow_nonneg hy 3)]) hs0.le

theorem center_D_small (hs : 100 ≤ S) (h3 : Y ≤ 3)
    (hd : D ≤ (52/100*Y + 11/5*Y^3)/S) :
    D ≤ 16/1000 + 66/1000*Y^2 := by
  refine hd.trans ((div_le_iff₀ (by linarith : 0 < S)).mpr ?_)
  linarith only [hs,h3,mul_le_mul_of_nonneg_right h3 (sq_nonneg Y),
    mul_le_mul_of_nonneg_right hs (sq_nonneg Y)]

theorem center_sum (hs : 0 < S) (h0 : 0 ≤ D)
    (he : E ≤ (26/100*Y^2 + 52/100*π*Y^4)/S^2)
    (hd : D ≤ (52/100*Y + 11/5*Y^3)/S) :
    E + D^2/2 ≤ envelope Y/S^2 := by
  have h := pow_le_pow_left₀ h0 hd 2
  rw [div_pow] at h
  refine (add_le_add he (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [div_right_comm _ (S^2),← add_div]
  unfold envelope
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [sq_nonneg Y,show 0 ≤ Y^4 by positivity,show 0 ≤ Y^6 by positivity,
    mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (show 0 ≤ Y^4 by positivity)]

theorem outer_sum (hs : 0 < S) (hy : 0 ≤ Y) (h0 : 0 ≤ D)
    (he : E ≤ (1/2*Y^2 + π*Y^4)/S^2)
    (hd : D ≤ (Y + 4*π/3*Y^3)/S) :
    E + D^2/2 ≤ 4*envelope Y/S^2 := by
  have hd' : D ≤ (Y+21/5*Y^3)/S := by
    refine hd.trans (div_le_div_of_nonneg_right ?_ hs.le)
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (pow_nonneg hy 3),pow_nonneg hy 3]
  have h := pow_le_pow_left₀ h0 hd' 2
  rw [div_pow] at h
  refine (add_le_add he (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [div_right_comm _ (S^2),← add_div]
  unfold envelope
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [sq_nonneg Y,show 0 ≤ Y^4 by positivity,show 0 ≤ Y^6 by positivity,
    mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (show 0 ≤ Y^4 by positivity)]

#print axioms center_D
#print axioms center_sum
#print axioms outer_sum
end Narrow

end
end Zeta.RiemannSiegel

