import Psi094.Arc.Kernel
import Psi094.Profile.Control
import Psi094.Profile.Local

namespace Psi094.Arc
open Finset Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Psi094.Bezier (control matrix entry D dot spec)
open Psi094.Profile (size estimate exactSum atCell control_eq accept_bound quota)
open Psi094.Profile.Data (numerators)
open Psi094.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem valid {b : ℕ} (hb : b ≤ 86240) (g : ℕ) (hg : g ∈ numerators) :
    Model (mode b) g (tone (mode b) g) := by
  have ht : 14 ≤ freq (mode b) g ∧ freq (mode b) g ≤ 4096 := Profile.bounds hg
  apply tone_ok (by change 80+12 ≤ 95;decide) ht.1
  intro j hj
  have hj' : (j:ℝ) ≤ 180000 := by
    exact_mod_cast (show j ≤ 180000 by simp only [mode,nat_add_eq] at hj;omega)
  have hs : 0 ≤ time (mode b) j := by unfold time;positivity
  refine (mul_le_mul_of_nonneg_right ht.2 hs).trans ?_
  norm_num [time,mode]
  linarith

theorem sample_error {b w i : ℕ} (hb : b ≤ 86240)
    (hw : rows (mode b) 11 numerators = w) (hi : i < 4096) :
    |estimate w i - exactSum (90109 + b + i)| ≤ 198/1000000 := by
  have ht := accurate (n:=11) (i:=i) (by decide) (valid hb) (by rw [size];decide) hi
  have he : left (mode b) 11 = 90109 + (b:ℝ) := by
    norm_num [left,right,mode,nat_add_eq];ring
  rw [size,hw,he] at ht
  rw [estimate,exactSum,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans
    (by norm_num [Orbit.cost,Q48R,Q48])

theorem control_dist {i : ℕ} {f g : ℕ → ℝ} (hi : i ∈ range 8)
    (h : ∀ j ∈ range 8, |f j-g j| ≤ 198/1000000) :
    |control i f - control i g| ≤ 312/1000000 := by
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [Psi094.Bezier.control,Psi094.Bezier.control,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hm : (∑ j ∈ range 8, |(entry i j:ℝ)| * (198/1000000)) ≤ 312/1000000*D := by
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (spec hi).2.2 (by norm_num : (0:ℝ) ≤ 198/1000000)).trans
      (by norm_num [D])
  refine le_trans (sum_le_sum fun j hj => ?_) hm
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)


theorem certified {w h k i : ℕ} (hc : cell w h k = true) (hi : i ∈ range 8) :
    |control i (fun j => estimate w (k+j))| ≤ quota (atCell h k) := by
  rw [cell,List.all_eq_true] at hc
  have hm : i ∈ [0,1,2,3,4,5,6,7] := by
    rw [mem_range] at hi
    interval_cases i <;> decide
  rw [control_eq w hi]
  simpa [quota,Bezier.scale] using accept_bound (hc i hm)

#print axioms sample_error
#print axioms certified
end
end Psi094.Arc
