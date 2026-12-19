import Psi094.Weight.Identity
import Psi094.Weight.Series

/-! The pole at w = 1 cancels. After removing the first partial
fraction, the remaining absolutely convergent series has no nearby pole. -/
namespace Psi094.Weight
open Complex Finset
open scoped Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def u (w : ℂ) := w^2 - 1/4
def smooth (w : ℂ) := 2*w/(1+w) + 2*w*(1-w)*series (u w)

lemma term_eq {w : ℂ} (hw : w ∈ integerComplement) (hz : ‖u w‖ ≤ 4/5)
    (n : ℕ) : term (u w) n = 1 / (((n:ℂ)+2)^2 - w^2) := by
  have h1 : 1-u w*(q n:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom hz n))
  have h2 : ((n:ℂ)+2)^2 - w^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa using (integerComplement_pow_two_ne_pow_two hw ((n:ℤ)+2)).symm
  have prod : (q n:ℂ) * (((n:ℂ)+2)^2-1/4) = 1 := by
    have hr : q n * (((n:ℝ)+2)^2-1/4) = 1 := by
      have hd : 4*((n:ℝ)+2)^2-1 > 0 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      rw [q];field_simp
    simpa using congrArg Complex.ofReal hr
  rw [term,div_eq_div_iff h1 h2,u]
  linear_combination prod

lemma cot_tail {w : ℂ} (hw : w ∈ integerComplement) (hz : ‖u w‖ ≤ 4/5)
    (n : ℕ) : cotTerm w (n+1) = (-2*w) * term (u w) n := by
  rw [cotTerm_identity hw,term_eq hw hz]
  push_cast
  rw [show (w + ((n:ℂ)+1+1)) * (w - ((n:ℂ)+1+1)) = -(((n:ℂ)+2)^2 - w^2) by ring,
      div_neg]
  ring

theorem J_eq {w : ℂ} (hw : w ∈ integerComplement) (hz : ‖u w‖ ≤ 4/5) :
    J w = smooth w := by
  have h1 : HasSum (cotTerm w) ((π:ℂ) * Complex.cot ((π:ℂ) * w) - 1/w) := by
    rw [cot_series_rep' hw]
    exact (summable_cotTerm hw).hasSum
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp_rw [cot_tail hw hz] at h2
  have he := h2.unique ((series_sum hz).mul_left (-2*w))
  rw [Finset.sum_range_one,cotTerm_identity hw] at he
  have h3 : w - 1 ≠ 0 := sub_ne_zero.mpr (integerComplement.ne_one hw)
  have h4 : w + 1 ≠ 0 := by simpa using integerComplement_add_ne_zero hw 1
  rw [J,smooth]
  have h0 : 1/w - (π:ℂ)*Complex.cot ((π:ℂ)*w) =
      -(2*w*(1/((w+1)*(w-1)))) + 2*w*series (u w) := by
    rw [Nat.cast_zero,zero_add] at he
    linear_combination -he
  rw [h0,mul_add,add_comm (1:ℂ) w]
  congr 1
  · field_simp
    ring
  · ring

#print axioms J_eq
end
end Psi094.Weight
