import Psi094.Bezier.Matrix

/-! The Bernstein form is used only for bounding the interpolating
polynomial. The approximation order follows from its signed binomial
identity with the exact transfer function. -/
namespace Psi094.Bezier
open Finset Psi094.Interp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def basis (x : ℝ) (i : ℕ) := x^i * (1-x)^(7-i) * (Nat.choose 7 i:ℝ)
def coeff (x : ℝ) (j : ℕ) :=
  (∑ i ∈ range 8, basis x i * (entry i j:ℝ)) / D
def q (x : ℝ) := x*(1-x)
def fact (x : ℝ) := q x * (2+q x)*(6+q x)*(12+q x) / 5040

theorem unity (x : ℝ) : (∑ i ∈ range 8, basis x i) = 1 := by
  change ∑ i ∈ range (7+1), x^i*(1-x)^(7-i)*(Nat.choose 7 i:ℝ) = 1
  rw [← add_pow,show x+(1-x) = 1 by ring,one_pow]

theorem basis_pos {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (i : ℕ) : 0 ≤ basis x i := by
  have hh : 0 ≤ 1-x := sub_nonneg.mpr hu
  unfold basis
  positivity

theorem normalize (x : ℝ) : (∑ j ∈ range 8, coeff x j) = 1 := by
  simp only [coeff,← Finset.sum_div]
  rw [Finset.sum_comm]
  have he : ∀ i ∈ range 8, (∑ j ∈ range 8, basis x i * (entry i j:ℝ)) = basis x i * D := by
    intro i hi
    rw [← Finset.mul_sum,(spec hi).2.1]
  rw [Finset.sum_congr rfl he,← Finset.sum_mul,unity]
  norm_num [D]

theorem factor (x : ℝ) (j : ℕ) (hj : j ∈ range 8) :
    coeff x j * (j-(3+x)) = fact x * (-1)^j * (Nat.choose 7 j:ℝ) := by
  rw [mem_range] at hj
  interval_cases j <;>
    norm_num [coeff,Finset.sum_range_succ,basis,entry,atom,matrix,D,fact,q,Nat.choose] <;> ring

theorem weights (x h : ℝ) :
    Weights 7 (-(3+x)*h) h (h*fact x) (coeff x) := by
  refine ⟨normalize x,?_⟩
  intro j hj
  rw [show offset (-(3+x)*h) h j = (j-(3+x))*h by unfold offset;ring,← mul_assoc,factor x j hj]
  ring

theorem factor_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : |fact x| ≤ 44/5040 := by
  have hl : 0 ≤ q x := mul_nonneg hx (sub_nonneg.mpr hu)
  have hb : q x ≤ 1/4 := by unfold q;nlinarith [sq_nonneg (2*x-1)]
  unfold fact
  rw [abs_of_nonneg (by positivity)]
  have he : (1/4:ℝ)*(2+1/4)*(6+1/4)*(12+1/4)/5040 ≤ 44/5040 := by norm_num
  exact le_trans (by gcongr) he

#print axioms weights
#print axioms factor_bound
end
end Psi094.Bezier
