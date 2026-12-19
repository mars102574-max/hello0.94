import Psi094.Continuous.Nodes

/-! A uniform stability and interpolation bound in the central cell.
A common carrier and a separate derivative certificate are unnecessary. -/
namespace Psi094.Continuous
open Finset Psi094.Interp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

lemma total_pos {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < total x :=
  lt_of_lt_of_le (by norm_num) (total_ge hx hu)

lemma abs_raw {x : ℝ} (hx : 0 < x) (hu : x < 1) {j : ℕ} (hj : j ∈ range 32) :
    |raw x j| ≤ raw x j + 2*(debt j:ℝ) := by
  have hh : 0 ≤ center x j := by
    have hd : 0 < 1-x := by linarith
    unfold center
    split_ifs <;> positivity
  have h := raw_lower hx hu hj
  exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) (debt j)]⟩

theorem stable {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    ∑ j ∈ range 32, |weight x j| ≤ 10/3 := by
  have ht := total_pos hx hu
  simp only [weight,abs_div,abs_of_pos ht,← sum_div]
  rw [div_le_iff₀ ht]
  have h := sum_le_sum fun j hj => abs_raw hx hu (j:=j) hj
  rw [sum_add_distrib,← mul_sum,debt_total,← show total x = ∑ j ∈ range 32, raw x j from rfl] at h
  linarith [total_ge hx hu]

def start (x h : ℝ) := -(15+x)*h

theorem interp {x : ℝ} (hx : 0 < x) (hu : x < 1) (h : ℝ) :
    Weights 31 (start x h) h (h/total x) (weight x) := by
  have ht := total_pos hx hu
  constructor
  · change ∑ j ∈ range 32, (raw x j / total x) = _
    rw [← sum_div]
    exact div_self ht.ne'
  · intro j _
    have he : offset (start x h) h j = dist x j * h := by
      unfold offset start dist;ring
    have hd := dist_ne hx hu j
    rw [he,weight,raw,bin]
    push_cast
    field_simp

/-- The error is proportional to γ even at γ = 0. This absorbs the
pole of the original kernel without a special first-zero estimate. -/
theorem error {x H h γ : ℝ} (hx : 0 < x) (hu : x < 1) (hh : 0 ≤ h)
    (hg : 0 ≤ γ) (hgH : γ ≤ H) :
    ‖transfer 31 (start x h) h (weight x) γ - 1‖ ≤
      h/557551170 * (h*H)^31 * γ := by
  have ht := total_pos hx hu
  have ha := transfer_error (interp hx hu h) (show |γ| ≤ γ from (abs_of_nonneg hg).le)
  rw [abs_of_nonneg hh,abs_of_nonneg (div_nonneg hh ht.le)] at ha
  have hd : h/total x ≤ h/557551170 :=
    div_le_div_of_nonneg_left hh (by norm_num) (total_ge hx hu)
  exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul hd
    (pow_le_pow_left₀ (mul_nonneg hh hg) (mul_le_mul_of_nonneg_left hgH hh) _)
    (by positivity) (by positivity)) hg)

#print axioms stable
#print axioms interp
#print axioms error
end
end Psi094.Continuous
