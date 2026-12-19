import Psi094.Interp.Slope

/-! 32 nodes for every fractional position in the central cell.
The normalized inverse-distance weights give the binomial derivative
identity exactly. The negative mass is bounded by an integer table. -/
namespace Psi094.Continuous
open Finset Psi094.Interp
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def bin (j : ℕ) : ℤ := (-1:ℤ)^j * (Nat.choose 31 j:ℤ)

def debt (j : ℕ) : ℕ :=
  if j < 15 then (if j%2=0 then (Nat.choose 31 j)/(15-j)+1 else 0)
  else if 16 < j then (if j%2=1 then (Nat.choose 31 j)/(j-16)+1 else 0)
  else 0

private theorem tab : ∀ i : Fin 32,
    (i.val < 15 → bin i.val ≤ (debt i.val:ℤ)*(15-i.val)) ∧
    (16 < i.val → -bin i.val ≤ (debt i.val:ℤ)*(i.val-16)) := by decide +kernel

private theorem debt_sum : ((List.range 32).map debt).sum = 644609610 := by decide +kernel
private theorem b15 : bin 15 = -300540195 := by decide +kernel
private theorem b16 : bin 16 = 300540195 := by decide +kernel

noncomputable section

def dist (x : ℝ) (j : ℕ) := (j:ℝ)-15-x
def raw (x : ℝ) (j : ℕ) := (bin j : ℝ) / dist x j
def center (x : ℝ) (j : ℕ) :=
  (if j=15 then 300540195/x else 0) + (if j=16 then 300540195/(1-x) else 0)
def total (x : ℝ) := ∑ j ∈ range 32, raw x j
def weight (x : ℝ) (j : ℕ) := raw x j / total x

theorem debt_total : ∑ j ∈ range 32, (debt j:ℝ) = 644609610 := by
  have h := List.sum_toFinset debt (List.nodup_range (n:=32))
  rw [List.toFinset_range,debt_sum] at h
  exact_mod_cast h

lemma dist_ne {x : ℝ} (hx : 0 < x) (hu : x < 1) (j : ℕ) : dist x j ≠ 0 := by
  unfold dist
  rcases le_or_gt j 15 with h|h
  · have : (j:ℝ) ≤ 15 := by exact_mod_cast h
    linarith
  · have : (16:ℝ) ≤ j := by exact_mod_cast (show 16 ≤ j by omega)
    linarith

lemma raw_lower {x : ℝ} (hx : 0 < x) (hu : x < 1) {j : ℕ} (hj : j ∈ range 32) :
    center x j - (debt j:ℝ) ≤ raw x j := by
  have hp := Nat.cast_nonneg (α:=ℝ) (debt j)
  obtain ⟨hm,hn⟩ := tab ⟨j,mem_range.mp hj⟩
  unfold center raw dist
  rcases lt_trichotomy j 15 with h|h|h
  · have hj' : (j:ℝ) < 15 := by exact_mod_cast h
    have h1 : (bin j:ℝ) ≤ (debt j:ℝ)*(15-j) := by exact_mod_cast (hm h)
    have h2 : j ≠ 16 := by omega
    simp only [h.ne,h2, ↓reduceIte,add_zero,zero_sub]
    rw [le_div_iff_of_neg (by linarith : (j:ℝ)-15-x < 0)]
    nlinarith
  · subst j
    norm_num [b15,show debt 15 = 0 by decide]
  · rcases eq_or_lt_of_le (show 16 ≤ j by omega) with he|he
    · subst j
      norm_num [b16,show debt 16 = 0 by decide]
    · have hj' : (16:ℝ) < j := by exact_mod_cast he
      have h1 : -(bin j:ℝ) ≤ (debt j:ℝ)*(j-16) := by exact_mod_cast (hn he)
      simp only [h.ne',he.ne', ↓reduceIte,add_zero,zero_sub]
      rw [le_div_iff₀ (by linarith : 0 < (j:ℝ)-15-x)]
      nlinarith

lemma total_ge {x : ℝ} (hx : 0 < x) (hu : x < 1) : 557551170 ≤ total x := by
  have he : ∑ j ∈ range 32, center x j = 300540195/x + 300540195/(1-x) := by
    simp [center,sum_add_distrib]
  have h := sum_le_sum (fun j hj => raw_lower hx hu (j:=j) hj)
  rw [sum_sub_distrib,he,debt_total] at h
  have hc : 1202160780 ≤ 300540195/x + 300540195/(1-x) := by
    have hd : 0 < 1-x := by linarith
    field_simp
    nlinarith [sq_nonneg (2*x-1)]
  unfold total
  linarith

#print axioms total_ge
end
end Psi094.Continuous
