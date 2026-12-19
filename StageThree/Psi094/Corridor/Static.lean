import Psi094.Weight.Pair

/-! Separate the term of order H⁻². This permits smaller window
heights on the intermediate ranges while retaining the same weights. -/
namespace Psi094.Corridor
open Complex Buthe Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3BandlimitedCert Psi094.Tail Psi094.Weight
open scoped Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem shifts {H : ℝ} (hH : 200 ≤ H) :
    bernPos (2*π/H)-1 ≤ piC/H + 8/H^2 ∧ 1-bernNeg (2*π/H) ≤ piC/H + 8/H^2 := by
  have hh : 0 < H := by linarith
  have ha : 0 < 2*π/H := by positivity
  have ha1 : 2*π/H ≤ 1 := (div_le_iff₀ hh).mpr (by linarith [Real.pi_lt_four])
  have hc : π/H ≤ piC/H := div_le_div_of_nonneg_right (by unfold piC; linarith [Real.pi_lt_d20]) hh.le
  refine ⟨(bernPos_sub_one_le ha ha1).trans ?_, (one_sub_bernNeg_le ha).trans ?_⟩
  · rw [show 2*π/H/2 = π/H by ring,show (2*π/H)^2/8 = (π^2/2)/H^2 by ring]
    exact add_le_add hc (div_le_div_of_nonneg_right
      (by nlinarith [Real.pi_lt_four,Real.pi_pos]) (sq_nonneg _))
  · rw [show 2*π/H/2 = π/H by ring]
    exact hc.trans (by have : 0 ≤ 8/H^2 := by positivity
                       linarith)

theorem paired {H x : ℝ} {A : ℕ} {bs : List ZeroBox}
    (hH : 200 ≤ H) (hx : 3 ≤ x) (hv : ValidWideZeroList 0 A bs) :
    let σ := 1 + 1 / Real.log x
    let bound := demand H bs x + 2*((positive A).card:ℝ)*rate H + Real.sqrt x*(8/H^2)
    Real.sqrt x * (bernPos (2 * Real.pi/H) - 1) - gvBoxSumM σ H x bs ≤ bound ∧
    Real.sqrt x * (1 - bernNeg (2 * Real.pi/H)) + gvBoxSumm σ H x bs ≤ bound := by
  obtain ⟨hs,hs2⟩ := sigma hx
  obtain ⟨hu,hl⟩ := sweep_error (x:=x) hH hs hs2 hv
  obtain ⟨he1,he2⟩ := split_sweep H (Real.log x) bs
  rw [he1] at hu
  rw [he2] at hl
  obtain ⟨hm,hp⟩ := shifts hH
  dsimp only [demand]
  constructor
  · linarith only [(abs_le.mp hu).1, mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg x),
      neg_le_abs (sweep H (Real.log x) bs (frozen 0 H))]
  · linarith only [(abs_le.mp hl).2, mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg x),
      le_abs_self (sweep H (Real.log x) bs (frozen 0 H))]

theorem drift {A : ℕ} {H : ℝ} (hh : 0 < H) (hd : ((positive A).card:ℝ)/H ≤ 343/100) :
    2*((positive A).card:ℝ)*rate H ≤ (686/100)*(30/H + 7/1000000000) := by
  unfold rate
  rw [show 2*((positive A).card:ℝ)*((30/H + 7/1000000000)/H) =
    (2*(((positive A).card:ℝ)/H))*(30/H + 7/1000000000) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

#print axioms paired
#print axioms drift
end
end Psi094.Corridor
