import Psi094.Bezier.Control
import Psi094.Bezier.Static

/-! Uniform bound on the interpolating polynomial of the *exact*
samples. The evaluated control values are perturbed only once. -/
namespace Psi094.Bezier
open Finset Psi094.Orbit.Pilot Psi094.Continuous
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def poly (x : ℝ) (f : ℕ → ℝ) := ∑ j ∈ range 8, coeff x j * f j

theorem poly_eq (x : ℝ) (f : ℕ → ℝ) :
    poly x f = ∑ i ∈ range 8, basis x i * control i f := by
  simp only [poly,coeff,control,div_mul_eq_mul_div,mul_div_assoc',
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_div,mul_assoc]
  rw [Finset.sum_comm]

theorem poly_bound {x b : ℝ} {f : ℕ → ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : ∀ i ∈ range 8, |control i f| ≤ b) : |poly x f| ≤ b := by
  rw [poly_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh : (∑ i ∈ range 8, basis x i*b) = b := by rw [← Finset.sum_mul,unity,one_mul]
  exact (sum_le_sum fun i hi => by
    rw [abs_mul,abs_of_nonneg (basis_pos hx hu i)]
    exact mul_le_mul_of_nonneg_left (h i hi) (basis_pos hx hu i)).trans_eq hh

theorem control_dist {i : ℕ} {f g : ℕ → ℝ} (hi : i ∈ range 8)
    (h : ∀ j ∈ range 8, |f j-g j| ≤ 253/1000000) :
    |control i f - control i g| ≤ 397/1000000 := by
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [control,control,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hm : (∑ j ∈ range 8, |(entry i j:ℝ)| * (253/1000000)) ≤ 397/1000000*D := by
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (spec hi).2.2 (by norm_num : (0:ℝ) ≤ 253/1000000)).trans
      (by norm_num [D])
  refine le_trans (sum_le_sum fun j hj => ?_) hm
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

theorem poly_cell {k : ℕ} {x t : ℝ} (hk : k < ncell) (hx : 0 ≤ x) (hu : x ≤ 1)
    (ht : t ≤ border k) :
    burn 37500000000 t + |poly x (fun j => exactSum (84877+((k+j:ℕ):ℝ)))| ≤
      812227/1000000 := by
  have hs := (burn_mono (by norm_num : (0:ℝ)<37500000000) ht).trans (price_bound hk)
  rw [add_comm,← le_sub_iff_add_le]
  apply poly_bound hx hu
  intro i hi
  have he := certified hk hi
  change _ + price k ≤ _ at he
  have hd := control_dist (f:=fun j => estimate (k+j))
      (g:=fun j => exactSum (84877+((k+j:ℕ):ℝ))) hi (fun j hj => sample_error (by
        rw [mem_range] at hj;unfold ncell at hk;omega))
  have hr := abs_le.mp hd
  norm_num [target,Bezier.scale] at he
  exact abs_le.mpr ⟨by linarith only [hr.2,hs,he,neg_le_abs (control i (fun j => estimate (k+j)))],
    by linarith only [hr.1,hs,he,le_abs_self (control i (fun j => estimate (k+j)))]⟩

#print axioms poly_cell
end
end Psi094.Bezier
