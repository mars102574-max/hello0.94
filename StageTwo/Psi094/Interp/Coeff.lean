import Psi094.Interp.Kernel
import Psi094.Interp.Signal

/-! Translate the executable conditions to the signed binomial identity,
its normalization, and quantitative bounds on the two amplification factors. -/
namespace Psi094.Interp
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

def coeff (v : ℕ → ℤ) (j : ℕ) : ℝ := (v j : ℝ) / (D : ℝ)
def shift (o : ℕ) : ℝ := -(o:ℝ) / den
def gap : ℝ := (stride:ℝ) / den
def pref (p : ℤ) : ℝ := (p:ℝ) / ((den:ℝ) * D)
theorem D_pos : (0:ℝ) < D := by norm_num [D]
theorem den_pos : (0:ℝ) < den := by norm_num [den]
theorem gap_value : gap = 3/64 := by norm_num [gap,den,stride]

theorem intSum_cast (f : ℕ → ℤ) :
    (intSum f : ℝ) = ∑ i ∈ range 16, (f i : ℝ) := by
  have h := List.sum_toFinset f (List.nodup_range (n:=16))
  rw [List.toFinset_range] at h
  rw [intSum,← h,Int.cast_sum]

theorem mass_cast (v : ℕ → ℤ) :
    (mass v : ℝ) = ∑ i ∈ range 16, |(v i : ℝ)| := by
  have h := List.sum_toFinset (fun i => (v i).natAbs) (List.nodup_range (n:=16))
  rw [List.toFinset_range] at h
  rw [mass,← h,Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp

private theorem tab : ∀ i : Fin 16, choose15 i.val =
    (-1:ℤ)^i.val * ((Nat.choose 15 i.val):ℤ) := by decide +kernel

theorem choose_cast {i : ℕ} (hi : i ∈ range 16) :
    (choose15 i:ℝ) = (-1:ℝ)^i * (Nat.choose 15 i:ℝ) := by
  have h := tab ⟨i,Finset.mem_range.mp hi⟩
  exact_mod_cast h

structure Verified (o : ℕ) (p : ℤ) (v : ℕ → ℤ) : Prop where
  weights : Weights 15 (shift o) gap (pref p) (coeff v)
  err : |pref p| ≤ 1/400000
  size : ∑ i ∈ range 16, |coeff v i| ≤ 7/4

theorem verifyWeights_sound {o : ℕ} {p : ℤ} {v : ℕ → ℤ}
    (hok : verifyWeights o p v = true) : Verified o p v := by
  simp only [verifyWeights,Bool.and_eq_true,Nat.ble_eq,beq_iff_eq,List.all_eq_true] at hok
  obtain ⟨⟨⟨hp,hm⟩,hs⟩,hv⟩ := hok
  have hd := D_pos
  have he := den_pos
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change ∑ j ∈ range 16, (v j:ℝ) / (D:ℝ) = 1
    rw [← Finset.sum_div,← intSum_cast,hs]
    simp
  · intro j hj
    have hj' : j ∈ range 16 := hj
    have h : (v j:ℝ) * (δ o j:ℝ) = (p:ℝ) * (choose15 j:ℝ) := by
      exact_mod_cast hv j (List.mem_range.mpr (Finset.mem_range.mp hj'))
    rw [choose_cast hj'] at h
    have hδ : (δ o j:ℝ) = (stride:ℝ)*j-o := by
      simp [δ]
    rw [hδ] at h
    unfold coeff offset shift gap pref
    field_simp
    linear_combination h
  · have h : |(p:ℝ)| * 400000 ≤ (den:ℝ)*D := by
      have h' : (p.natAbs:ℝ) * 400000 ≤ (den:ℝ)*D := by exact_mod_cast hp
      simpa using h'
    rw [pref,abs_div,abs_of_pos (mul_pos he hd)]
    exact (div_le_div_iff₀ (mul_pos he hd) (by norm_num)).mpr (by rwa [one_mul])
  · have h : 4*(mass v:ℝ) ≤ 7*(D:ℝ) := by exact_mod_cast hm
    simp only [coeff,abs_div,abs_of_pos hd,← Finset.sum_div,← mass_cast]
    apply (div_le_div_iff₀ hd (by norm_num)).mpr
    rwa [mul_comm]

#print axioms verifyWeights_sound
end
end Psi094.Interp
