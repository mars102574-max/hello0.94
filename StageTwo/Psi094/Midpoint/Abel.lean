import Psi094.Midpoint.Transfer

/-! Partial summation for the true count. Only the upper count at the
right end of a cell enters its integral cost. In particular, counting
uncertainty does not accumulate as a fixed charge per cell. -/
namespace Psi094.Midpoint
open Finset Complex Psi094.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def invHeight (i : Z) : ℝ := if 1146 < ordinate i then 1 / ordinate i else 0

def mass (t : ℕ) : ℝ := ∑ i ∈ positive t, invHeight i

def potential (t : ℕ) : ℝ := mass t - ((positive t).card:ℝ) / t

lemma mass_base : mass 1146 = 0 := by
  refine sum_eq_zero ?_
  intro i hi
  have h : ordinate i ≤ 1146 := by simpa [ordinate] using (mem_positive.mp hi).2
  simp [invHeight,not_lt.mpr h]

lemma mass_mono {a b : ℕ} (h : a ≤ b) : mass a ≤ mass b := by
  apply sum_le_sum_of_subset_of_nonneg (positive_mono h)
  intro i hi _
  have hp : 0 < ordinate i := (mem_positive.mp hi).1
  unfold invHeight
  split <;> positivity

lemma mass_step {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    mass b ≤ mass a + (((positive b).card:ℝ)-(positive a).card)/a := by
  have h := positive_mono hab
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hcard : ((strip a b).card:ℝ) = ((positive b).card:ℝ)-(positive a).card := by
    rw [strip,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  have he : mass b = mass a + ∑ i ∈ strip a b, invHeight i :=
    by rw [add_comm]; exact (Finset.sum_sdiff h).symm
  rw [he,← hcard]
  refine add_le_add le_rfl ?_
  have hl : (∑ i ∈ strip a b, invHeight i) ≤ ∑ _i ∈ strip a b, (1:ℝ)/a := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    have hh : (a:ℝ) < ordinate i := by
      by_contra! hy
      exact hn (mem_positive.mpr ⟨(mem_positive.mp hm).1,hy⟩)
    unfold invHeight
    split
    · exact div_le_div_of_nonneg_left zero_le_one ha0 hh.le
    · positivity
  simpa only [sum_const,nsmul_eq_mul,mul_one_div] using hl

theorem potential_step {a b n : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hn : (positive b).card ≤ n) :
    potential b ≤ potential a + (n:ℝ)*((b:ℝ)-a)/((a:ℝ)*b) := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hb0 : (0:ℝ) < b := by exact_mod_cast (lt_of_lt_of_le ha hab)
  have hh : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have he' : ((positive b).card:ℝ)*((b:ℝ)-a)/((a:ℝ)*b) =
      ((positive b).card:ℝ)/a-(positive b).card/b := by field_simp
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hn) hh)
    (mul_pos ha0 hb0).le
  rw [he'] at h
  have hm := mass_step ha hab
  rw [sub_div] at hm
  unfold potential
  linarith only [h,hm]

theorem mass_upper {a b lo hi : ℕ} {E : ℝ}
    (hl : lo ≤ (positive a).card) (hh : (positive b).card ≤ hi)
    (hd : potential b ≤ potential a + E) :
    mass b ≤ mass a + E + hi/(b:ℝ)-lo/(a:ℝ) := by
  have hu := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hh)
    (Nat.cast_nonneg (α:=ℝ) b)
  have he := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hl)
    (Nat.cast_nonneg (α:=ℝ) a)
  unfold potential at hd
  linarith only [hd,hu,he]

#print axioms potential_step
end
end Psi094.Midpoint
