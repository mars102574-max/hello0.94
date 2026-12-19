import Psi094.RS.Flip
import Psi094.RS.Coeff
import Psi094.RS.Solve

/-! Simultaneous integer evaluations of the constant and linear
coefficients, valid at every p in [0,1] including 1/4, 1/2, 3/4. -/
namespace Psi094.RS.Horner
open Real Poly Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

theorem chart_eval {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |correction p - val (chart p) p0| ≤ 2/10^16 ∧
    |iteratedDeriv 3 correction p / 64 - flip p (val (chart p) p3)| ≤ 4/10^12 := by
  have hz := chart_bound h0 h1
  by_cases h : 2*p ≤ 1
  · have ht := approx (c:=1/4) (h:=1/4) (Or.inl ⟨rfl,rfl⟩) hz
    have he : 1/4 + 1/4 * chart p = p := by
      rw [chart,abs_of_nonpos (by linarith)]
      ring
    rw [he,show (1/4:ℝ)^3 * iteratedDeriv 3 correction p =
      iteratedDeriv 3 correction p / 64 by ring] at ht
    simp only [flip,h,↓reduceIte]
    exact ht
  · have ht := approx (c:=3/4) (h:= -1/4) (Or.inr ⟨rfl,rfl⟩) hz
    have he : 3/4 + -1/4 * chart p = p := by
      rw [chart,abs_of_pos (by linarith)]
      ring
    rw [he] at ht
    refine ⟨ht.1,?_⟩
    simp only [flip,h,↓reduceIte]
    rw [← abs_neg]
    rw [show -(iteratedDeriv 3 correction p/64 - -val (chart p) p3) =
      (-1/4:ℝ)^3 * iteratedDeriv 3 correction p - val (chart p) p3 by ring]
    exact ht.2

def y0 (m : ℕ) := (zero m:ℝ)/D
def y1 (m : ℕ) := -(kr*((oddJet m:ℝ)/D))

theorem evaluate {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : |(m:ℝ)/S-p| ≤ 1/2^48) :
    |y0 m - correction p| ≤ 5/10^13 ∧ |y1 m - correctionLinear p| ≤ 4/10^13 := by
  obtain ⟨h0',h1'⟩ := chart_eval h0 h1
  obtain ⟨hz,ht⟩ := estimates h0 h1 h
  constructor
  · rw [abs_sub_comm] at h0'
    exact (abs_sub_le ..).trans ((add_le_add hz h0').trans (by norm_num))
  have hv : |flip p (val (chart p) p3)| ≤ 1 := by
    have hu := certain _ p3 size3 (chart_bound h0 h1)
    unfold flip
    split <;> simpa using hu
  have hk := transfer hv h1' ht
  rw [correctionLinear_eq,show -iteratedDeriv 3 correction p / (96 * π^2) =
    -(kp*(iteratedDeriv 3 correction p/64)) by unfold kp;ring]
  exact hk

theorem zero_size {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : |correction p| ≤ 2 := by
  have hu : |val (chart p) p0| ≤ 1 := by simpa using certain _ p0 size0 (chart_bound h0 h1)
  have hh := (abs_sub_abs_le_abs_sub ..).trans (chart_eval h0 h1).1
  linarith

#print axioms chart_eval
#print axioms evaluate
#print axioms zero_size
end
end Psi094.RS.Horner
