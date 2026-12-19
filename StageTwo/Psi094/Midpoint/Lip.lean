import Psi094.Midpoint.Abel
import Opt.Stage3BandlimitedWeighted

/-! A width cap replaces per-row rounding. Below height 1146 we use the
original high-precision boxes. The other boxes need only a width bound,
even when they straddle an internal counting boundary. -/
namespace Psi094.Midpoint
open Complex Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Psi094.Tail OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def width (b : ZeroBox) := (b.upper:ℝ) - (b.lower:ℝ)

def Fine (δ : ℝ) (b : ZeroBox) : Prop :=
  width b ≤ δ ∧ ((b.lower:ℝ) ≤ 1146 → width b ≤ 1/(2:ℝ)^64)

def small (i : Z) : ℝ := if 1146 < ordinate i then 0 else 1/10^16

lemma high_inv {g y : ℝ} (hg : 1145 ≤ g) (hy : 0 < y) (he : y ≤ g+1) :
    88/g + 4/g^2 ≤ (881/10)/y := by
  have hp : 0 < g := by linarith
  have h1 : 88/g+4/g^2 ≤ (881/10)/(g+1) := by
    field_simp
    nlinarith
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hy he)

lemma high_lip {H T y : ℝ} {b : ZeroBox} (hH : 2000 ≤ H) (ht : T ≤ 44)
    (hy : 1146 < y) (hu : y ≤ (b.upper:ℝ)) (hw : width b ≤ 1) :
    gvBoxLipWeight H T b ≤ 881/10*(1/y+1/H) := by
  have hp : 0 < H := by linarith
  unfold width at hw
  have hg : 1145 ≤ (b.lower:ℝ) := by linarith
  have hg' : 0 < (b.lower:ℝ) := by linarith
  have h1 := high_inv hg (show 0 < y by linarith) (by linarith)
  have h2 : 88/H + 200/H^2 ≤ (881/10)/H := by field_simp;linarith
  have h3 := mul_le_mul_of_nonneg_right ht
    (show (0:ℝ) ≤ 2/(b.lower:ℝ)+2/H by positivity)
  rw [gvBoxLipWeight,ite_eq_left (by linarith : (1:ℝ) ≤ (b.lower:ℝ))]
  linear_combination h1+h2+h3

lemma low_lip {H T : ℝ} (hH : 2000 ≤ H) (ht : T ≤ 44) (b : ZeroBox) :
    gvBoxLipWeight H T b ≤ 510 := by
  have hp : 1 ≤ H := by linarith
  have hp' : 0 < H := by linarith
  unfold gvBoxLipWeight
  split
  · rename_i hg
    have h1 : 2/(b.lower:ℝ) ≤ 2 := div_le_self (by norm_num) hg
    have h2 : 2/H ≤ 2 := div_le_self (by norm_num) hp
    have h3 : 4/(b.lower:ℝ)^2 ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ hg)
    have h4 : 200/H^2 ≤ 200 := div_le_self (by norm_num) (one_le_pow₀ hp)
    have h5 : (0:ℝ) ≤ 2/(b.lower:ℝ) + 2/H := by
      have : 0 < (b.lower:ℝ) := by linarith
      positivity
    linarith [mul_le_mul_of_nonneg_right ht h5]
  · linarith

theorem local_bound {H T δ : ℝ} {b : ZeroBox} {i : Z} (hH : 2000 ≤ H)
    (ht : T ≤ 44) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (h0 : 0 ≤ width b) (hf : Fine δ b) (hc : b.contains (riemannXiZeros i)) :
    width b * gvBoxLipWeight H T b ≤ small i + δ*(881/10)*(invHeight i+1/H) := by
  have hp : 0 < H := by linarith
  have hu : ordinate i ≤ (b.upper:ℝ) := hc.2
  have hl : (b.lower:ℝ) ≤ ordinate i := hc.1
  unfold small invHeight
  by_cases hy : 1146 < ordinate i
  · simp only [hy, ↓reduceIte,zero_add,mul_assoc]
    have hy0 : 0 < ordinate i := by linarith
    exact mul_le_mul_of_nonneg_left (high_lip hH ht hy hu (hf.1.trans hd1)) h0 |>.trans
      (mul_le_mul_of_nonneg_right hf.1 (by positivity))
  · simp only [hy, ↓reduceIte,zero_add]
    have hw := hf.2 (by linarith)
    refine (mul_le_mul_of_nonneg_left (low_lip hH ht b) h0).trans
      ((mul_le_mul_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 510)).trans ?_)
    exact le_trans (by norm_num : (1/(2:ℝ)^64)*510 ≤ 1/10^16)
      (le_add_of_nonneg_right (by positivity))

#print axioms local_bound
end
end Psi094.Midpoint
