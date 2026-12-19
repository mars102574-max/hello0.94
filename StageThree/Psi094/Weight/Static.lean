import Psi094.Weight.Freeze

/-! A single rational static coefficient works at every height used for
the top decade. No log approximation is used for the static penalty. -/
namespace Psi094.Weight
open Buthe.Opt.Stage3Bandlimited
open scoped Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem static_rate {H : ℝ} (hH : 20000000000 ≤ H) :
    bernPos (2*π/H)-1 ≤ piC/H ∧ 1-bernNeg (2*π/H) ≤ piC/H := by
  have hh : 0 < H := by linarith
  have ha : 0 < 2*π/H := by positivity
  have ha1 : 2*π/H ≤ 1 := (div_le_iff₀ hh).mpr (by linarith [Real.pi_lt_four])
  have hb : 8/H ≤ 4/10000000000 := (div_le_iff₀ hh).mpr (by linarith)
  have hc : π + π^2/(2*H) ≤ piC := by
    have hd : π^2/(2*H) ≤ 8/H := by
      field_simp
      nlinarith [Real.pi_lt_four,Real.pi_pos]
    unfold piC
    linarith [Real.pi_lt_d20]
  refine ⟨(bernPos_sub_one_le ha ha1).trans ?_, (one_sub_bernNeg_le ha).trans ?_⟩
  · rw [show 2*π/H/2 + (2*π/H)^2/8 = (π + π^2/(2*H))/H by field_simp;ring]
    exact div_le_div_of_nonneg_right hc hh.le
  · rw [show 2*π/H/2 = π/H by ring]
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ π^2/(2*H) by positivity]) hh.le

theorem sigma {x : ℝ} (hx : 3 ≤ x) :
    0 < 1+1/Real.log x ∧ 1+1/Real.log x ≤ 2 := by
  have ht : 1 < Real.log x := by
    rw [← Real.exp_lt_exp,Real.exp_log (by linarith : 0 < x)]
    linarith [Real.exp_one_lt_d9]
  have ht0 : 0 < Real.log x := by linarith
  exact ⟨by positivity, by linarith [(div_le_one ht0).mpr ht.le]⟩

#print axioms static_rate
end
end Psi094.Weight
