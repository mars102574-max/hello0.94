import Psi094.Profile.Sweep
import Psi094.Bezier.Envelope

namespace Psi094.Profile
open Finset Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Psi094.Bezier (control matrix entry D dot dot_value gap_abs spec)
open Psi094.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

lemma accept_bound {cap s : ℕ} {z : ℕ × ℕ} (h : accept cap s z = true) :
    |2*(((z.1:ℝ)-z.2)/(D*Q48R)-count)| + (s:ℝ)/Bezier.scale ≤ (cap:ℝ)/Bezier.scale := by
  let n := z.2 + count*(D*Q48)
  have ht : 2*Bezier.scale*(z.1-n+(n-z.1)) + s*(D*Q48) ≤ cap*(D*Q48) :=
    Nat.le_of_ble_eq_true h
  have h' : 2*(Bezier.scale:ℝ)*(((z.1-n+(n-z.1)):ℕ):ℝ) + s*(D*Q48R) ≤ (cap:ℝ)*(D*Q48R) := by
    exact_mod_cast ht
  rw [gap_abs] at h'
  unfold n at h'
  push_cast at h'
  have hs (a t : ℝ) (hle : 2*(Bezier.scale:ℝ)*|a|+t ≤ (cap:ℝ)*(D*Q48R)) :
      2*(Bezier.scale:ℝ)*a+t ≤ (cap:ℝ)*(D*Q48R) ∧ 2*(Bezier.scale:ℝ)*(-a)+t ≤ (cap:ℝ)*(D*Q48R) := by
    exact ⟨(add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)) _).trans hle,
      (add_le_add_left (mul_le_mul_of_nonneg_left (neg_le_abs a) (by positivity)) _).trans hle⟩
  have hm := hs _ _ h'
  rw [← le_sub_iff_add_le,abs_le]
  norm_num [count,Bezier.scale,D,Q48R,Q48] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2]

theorem control_eq (w : ℕ) {i : ℕ} (hi : i ∈ range 8) (k : ℕ) :
    let z := dot w k (matrix i)
    control i (fun j => estimate w (k+j)) = 2*(((z.1:ℝ)-z.2)/(D*Q48R)-count) := by
  have hd := dot_value w k (matrix i)
  rw [(spec hi).1] at hd
  change ((dot w k (matrix i)).1:ℝ) - (dot w k (matrix i)).2 =
      ∑ j ∈ range 8, (entry i j:ℝ)*digit w (k+j) at hd
  dsimp only
  rw [hd]
  simp only [Psi094.Bezier.control,estimate,value,mul_sub,Finset.sum_sub_distrib]
  have h1 (j : ℕ) : (entry i j:ℝ)*(2*((digit w (k+j):ℝ)/Q48R)) =
      2*((entry i j:ℝ)*digit w (k+j))/Q48R := by ring
  simp only [h1,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,(spec hi).2.1]
  norm_num [D,count,Q48R,Q48]
  ring

theorem certified {w b h k i : ℕ} (hc : cell w b h k = true) (hi : i ∈ range 8) :
    |control i (fun j => estimate w (k+j))| + (cost (b+k):ℝ)/Bezier.scale ≤
      (atCell h k:ℝ)/Bezier.scale := by
  rw [cell,List.all_eq_true] at hc
  have hm : i ∈ [0,1,2,3,4,5,6,7] := by
    rw [mem_range] at hi
    interval_cases i <;> decide
  rw [control_eq w hi]
  exact accept_bound (hc i hm)

theorem control_dist {i : ℕ} {f g : ℕ → ℝ} (hi : i ∈ range 8)
    (h : ∀ j ∈ range 8, |f j-g j| ≤ 66/1000000) :
    |control i f - control i g| ≤ 104/1000000 := by
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [Psi094.Bezier.control,Psi094.Bezier.control,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hm : (∑ j ∈ range 8, |(entry i j:ℝ)| * (66/1000000)) ≤ 104/1000000*D := by
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (spec hi).2.2 (by norm_num : (0:ℝ) ≤ 66/1000000)).trans
      (by norm_num [D])
  refine le_trans (sum_le_sum fun j hj => ?_) hm
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

#print axioms certified
#print axioms control_dist
end
end Psi094.Profile
