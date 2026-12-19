import Psi094.RS.Horner
import Psi094.RS.Sinc

/-! Approximate the fourth root factor using the same fractional
part as the correction. The certificate only needs a floor square
root and a division on natural numbers. -/
namespace Psi094.RS.Horner
open Real
set_option autoImplicit false
set_option maxHeartbeats 2400000

def root (ν m : ℕ) : ℕ := Nat.sqrt (S^3/(ν*S+m))

noncomputable section
def scale (ν m : ℕ) := (root ν m:ℝ)/S
def fac (u : ℝ) := 1/Real.sqrt u

lemma fac_bounds {u : ℝ} (h : 4 ≤ u) : 0 ≤ fac u ∧ fac u ≤ 1/2 := by
  have h2 : 2 ≤ Real.sqrt u := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  exact ⟨by unfold fac; positivity,one_div_le_one_div_of_le (by norm_num) h2⟩

lemma fac_lip {u v : ℝ} (hu : 4 ≤ u) (hv : 4 ≤ v) :
    |fac v - fac u| ≤ |v-u| := by
  have a : 2 ≤ Real.sqrt u := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have b : 2 ≤ Real.sqrt v := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hl : 1 ≤ (Real.sqrt v + Real.sqrt u)*Real.sqrt u*Real.sqrt v := by
    have hi := mul_le_mul (by linarith : 1 ≤ Real.sqrt v+Real.sqrt u) (by linarith : 1 ≤ Real.sqrt u)
      (by norm_num) (by positivity)
    nlinarith [mul_le_mul hi b (by norm_num) (by positivity)]
  have he : (fac v - fac u)*((Real.sqrt v + Real.sqrt u)*Real.sqrt u*Real.sqrt v) = u-v := by
    have hu' : 0 < Real.sqrt u := by linarith
    have hv' : 0 < Real.sqrt v := by linarith
    unfold fac
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ u by linarith),Real.sq_sqrt (show 0 ≤ v by linarith)]
  rw [abs_sub_comm v u,← he,abs_mul,abs_of_pos (show 0 <
    (Real.sqrt v + Real.sqrt u)*Real.sqrt u*Real.sqrt v by linarith)]
  exact le_mul_of_one_le_right (abs_nonneg _) hl

theorem root_good {ν : ℕ} (hν : 4 ≤ ν) (m : ℕ) :
    scale ν m ≤ fac (ν + (m:ℝ)/S) ∧ fac (ν + (m:ℝ)/S) ≤ scale ν m + 1/S := by
  have hs : 0 < S := by decide
  have hd : 0 < ν*S+m := Nat.add_pos_left (Nat.mul_pos (by omega) hs) _
  have hlo : root ν m ^ 2 * (ν*S+m) ≤ S^3 :=
    (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le' _)
  have hhi : S^3 < (root ν m + 1)^2 * (ν*S+m) := by
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  have hsr := (Nat.cast_pos (α:=ℝ)).mpr hs
  have hνr : (4:ℝ) ≤ ν := by exact_mod_cast hν
  have hd' : 0 < (ν:ℝ)*S + m := by positivity
  have hv : 0 < (ν:ℝ) + (m:ℝ)/S := by positivity
  have he : fac ((ν:ℝ) + (m:ℝ)/S)^2 = (S:ℝ)/((ν:ℝ)*S + m) := by
    rw [fac,div_pow,Real.sq_sqrt hv.le,one_pow]
    field_simp
  have ha : (root ν m:ℝ)^2 * ((ν:ℝ)*S + m) ≤ (S:ℝ)^3 := by exact_mod_cast hlo
  have hb : (S:ℝ)^3 < ((root ν m:ℝ)+1)^2 * ((ν:ℝ)*S + m) := by exact_mod_cast hhi
  unfold scale
  constructor
  · apply le_of_sq_le_sq _ (by unfold fac; positivity)
    rw [he,div_pow,div_le_div_iff₀ (by positivity) hd',← pow_succ']
    exact ha
  · rw [← add_div]
    apply le_of_sq_le_sq _ (by positivity)
    rw [he,div_pow,div_le_div_iff₀ hd' (by positivity),← pow_succ']
    exact hb.le

theorem scale_good {ν m : ℕ} {p : ℝ} (hν : 4 ≤ ν) (h0 : 0 ≤ p)
    (h : |(m:ℝ)/S-p| ≤ 1/2^48) :
    0 ≤ scale ν m ∧ scale ν m ≤ 1/2 ∧ |scale ν m - fac (ν+p)| ≤ 4/10^15 := by
  have hν' : (4:ℝ) ≤ ν := by exact_mod_cast hν
  have hu : 4 ≤ (ν:ℝ) + p := by linarith
  have hv : 4 ≤ (ν:ℝ) + (m:ℝ)/S := by
    exact hν'.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hl,hh⟩ := root_good hν m
  refine ⟨by unfold scale;positivity,hl.trans (fac_bounds hv).2,?_⟩
  have he := fac_lip hu hv
  rw [add_sub_add_left_eq_sub] at he
  have ha := abs_le.mp (he.trans h)
  have hS : (1:ℝ)/S + 1/2^48 ≤ 4/10^15 := by norm_num [S]
  rw [abs_le]
  constructor
  · linarith only [ha.1,hS,hh]
  · linarith only [ha.2,hl]

#print axioms root_good
#print axioms scale_good
end
end Psi094.RS.Horner

