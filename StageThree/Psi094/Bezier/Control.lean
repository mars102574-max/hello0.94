import Psi094.Bezier.Cardinal
import Psi094.Bezier.Checked
import Psi094.Orbit.Pilot

namespace Psi094.Bezier
open Finset Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Psi094.Orbit Psi094.Orbit.Pilot
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def control (i : ℕ) (f : ℕ → ℝ) := (∑ j ∈ range 8, (entry i j:ℝ)*f j) / D

lemma gap_abs (a b : ℕ) :
    (((a-b+(b-a):ℕ)):ℝ) = |(a:ℝ) - b| := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
      abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]

lemma accept_bound {s : ℕ} {z : ℕ × ℕ} (h : accept s z = true) :
    |2*(((z.1:ℝ)-z.2)/(D*Q48R)-count)| + (s:ℝ)/Bezier.scale ≤ target/Bezier.scale := by
  let n := z.2 + count*(D*Q48)
  have ht : 2*Bezier.scale*(z.1-n+(n-z.1)) + s*(D*Q48) ≤ target*(D*Q48) :=
    Nat.le_of_ble_eq_true h
  have h' : 2*(Bezier.scale:ℝ)*(((z.1-n+(n-z.1)):ℕ):ℝ) + s*(D*Q48R) ≤ target*(D*Q48R) := by
    exact_mod_cast ht
  rw [gap_abs] at h'
  unfold n at h'
  push_cast at h'
  have hs (a t : ℝ) (hle : 2*(Bezier.scale:ℝ)*|a|+t ≤ target*(D*Q48R)) :
      2*(Bezier.scale:ℝ)*a+t ≤ target*(D*Q48R) ∧ 2*(Bezier.scale:ℝ)*(-a)+t ≤ target*(D*Q48R) := by
    exact ⟨(add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)) _).trans hle,
      (add_le_add_left (mul_le_mul_of_nonneg_left (neg_le_abs a) (by positivity)) _).trans hle⟩
  have hm := hs _ _ h'
  rw [← le_sub_iff_add_le,abs_le]
  norm_num [count,Bezier.scale,D,Q48R,Q48,target] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2]

theorem control_eq {i : ℕ} (hi : i ∈ range 8) (k : ℕ) :
    let z := dot total k (matrix i)
    control i (fun j => estimate (k+j)) = 2*(((z.1:ℝ)-z.2)/(D*Q48R)-count) := by
  have hd := dot_value total k (matrix i)
  rw [(spec hi).1] at hd
  change ((dot total k (matrix i)).1:ℝ) - (dot total k (matrix i)).2 =
      ∑ j ∈ range 8, (entry i j:ℝ)*digit total (k+j) at hd
  dsimp only
  rw [hd]
  simp only [control,estimate,value,mul_sub,Finset.sum_sub_distrib]
  have h1 (j : ℕ) : (entry i j:ℝ)*(2*((digit total (k+j):ℝ)/Q48R)) =
      2*((entry i j:ℝ)*digit total (k+j))/Q48R := by ring
  simp only [h1,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,(spec hi).2.1]
  norm_num [D,count,Q48R,Q48]
  ring

theorem certified {k i : ℕ} (hk : k < ncell) (hi : i ∈ range 8) :
    |control i (fun j => estimate (k+j))| + (cost k:ℝ)/Bezier.scale ≤ target/Bezier.scale := by
  have h := checked k hk
  rw [cell,List.all_eq_true] at h
  have hm : i ∈ [0,1,2,3,4,5,6,7] := by
    rw [mem_range] at hi
    interval_cases i <;> decide
  rw [control_eq hi]
  exact accept_bound (h i hm)

#print axioms certified
end
end Psi094.Bezier
