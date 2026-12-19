import Psi094.RS.Sinc

/-! The coordinate z lies in [-1,1]. Write r = π/2,
u = r z and w = u(2-z)/4. The equation used for the correction
and its derivatives is D(z) f(z) = A(z), where D = sinc u and
A = ((2-z)/4) sinc w. All derivatives here are with respect to z. -/
namespace Psi094.RS
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def a (z : ℝ) := (2-z)/4
def b (r z : ℝ) := r*z
def w (r z : ℝ) := a z * b r z
def v (r z : ℝ) := r*(1-z)/2
def g (r : ℝ) := -r/2
def d (r : ℝ) (j : ℕ) (z : ℝ) := r^j * S j (b r z)
def f (r : ℝ) (j : ℕ) (z : ℝ) := S j (w r z)

def a0 (r z : ℝ) := a z*f r 0 z
def a1 (r z : ℝ) := (-1/4)*f r 0 z + a z*v r z*f r 1 z
def a2 (r z : ℝ) := ((-1/2)*v r z+a z*g r)*f r 1 z + a z*v r z^2*f r 2 z
def a3 (r z : ℝ) := (-3/4)*g r*f r 1 z +
    ((-3/4)*v r z^2+3*a z*v r z*g r)*f r 2 z + a z*v r z^3*f r 3 z

variable (r z : ℝ)

theorem a_diff : HasDerivAt a (-1/4) z := by
  unfold a
  simpa using (((hasDerivAt_id' z).const_sub 2).div_const 4)

theorem b_diff : HasDerivAt (b r) r z := by
  unfold b
  simpa using ((hasDerivAt_id' z).const_mul r)

theorem v_diff : HasDerivAt (v r) (g r) z := by
  unfold g v
  simpa using ((((hasDerivAt_id' z).const_sub 1).const_mul r).div_const 2)

theorem w_diff : HasDerivAt (w r) (v r z) z := by
  convert (a_diff z).mul (b_diff r z) using 1
  · rfl
  unfold a b v
  ring

theorem d_diff (j : ℕ) : HasDerivAt (d r j) (d r (j+1) z) z := by
  unfold d
  convert ((S_diff j (b r z)).comp z (b_diff r z)).const_mul (r^j) using 1
  · rfl
  ring

theorem f_diff (j : ℕ) : HasDerivAt (f r j) (f r (j+1) z * v r z) z := by
  unfold f
  exact (S_diff j (w r z)).comp z (w_diff r z)

theorem a0_diff : HasDerivAt (a0 r) (a1 r z) z := by
  convert (a_diff z).mul (f_diff r z 0) using 1
  · rfl
  unfold a1
  ring

theorem a1_diff : HasDerivAt (a1 r) (a2 r z) z := by
  convert ((f_diff r z 0).const_mul (-1/4)).add
    (((a_diff z).mul (v_diff r z)).mul (f_diff r z 1)) using 1
  · rfl
  unfold a2
  simp only [Pi.mul_apply]
  ring

theorem a2_diff : HasDerivAt (a2 r) (a3 r z) z := by
  have hu := ((v_diff r z).const_mul (-1/2)).add ((a_diff z).mul_const (g r))
  have hv := (a_diff z).mul ((v_diff r z).pow 2)
  convert (hu.mul (f_diff r z 1)).add (hv.mul (f_diff r z 2)) using 1
  · rfl
  unfold a3
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply]
  ring

structure Derivs (F : ℕ → ℝ → ℝ) : Prop where
  step : ∀ j z, HasDerivAt (F j) (F (j+1) z) z

theorem products {F : ℕ → ℝ → ℝ} (hf : Derivs F)
    (eq : ∀ t, d r 0 t*F 0 t = a0 r t) :
    d r 0 z * F 1 z + d r 1 z * F 0 z = a1 r z ∧
    d r 0 z * F 2 z + 2*d r 1 z * F 1 z + d r 2 z * F 0 z = a2 r z ∧
    d r 0 z * F 3 z + 3*d r 1 z * F 2 z + 3*d r 2 z * F 1 z +
      d r 3 z * F 0 z = a3 r z := by
  have he1 : ∀ t, d r 0 t * F 1 t + d r 1 t * F 0 t = a1 r t := by
    intro t
    have h := (d_diff r t 0).mul (hf.step 0 t)
    have e : d r 0 * F 0 = a0 r := funext eq
    rw [e] at h
    rw [← h.unique (a0_diff r t)]
    ring
  have he2 : ∀ t, d r 0 t * F 2 t + 2*d r 1 t * F 1 t +
      d r 2 t * F 0 t = a2 r t := by
    intro t
    have h := ((d_diff r t 0).mul (hf.step 1 t)).add ((d_diff r t 1).mul (hf.step 0 t))
    have e : (fun u => (d r 0 * F 1) u + (d r 1 * F 0) u) = a1 r := funext he1
    change HasDerivAt (fun u => (d r 0 * F 1) u + (d r 1 * F 0) u) _ t at h
    rw [e] at h
    rw [← h.unique (a1_diff r t)]
    ring
  refine ⟨he1 z,he2 z,?_⟩
  have h := (((d_diff r z 0).mul (hf.step 2 z)).add
    (((d_diff r z 1).const_mul 2).mul (hf.step 1 z))).add
    ((d_diff r z 2).mul (hf.step 0 z))
  have e : (fun t => d r 0 t * F 2 t + 2*d r 1 t * F 1 t +
      d r 2 t * F 0 t) = a2 r := funext he2
  change HasDerivAt (fun t => d r 0 t * F 2 t + 2*d r 1 t * F 1 t +
      d r 2 t * F 0 t) _ z at h
  rw [e] at h
  rw [← h.unique (a2_diff r z)]
  ring

#print axioms products
end
end Psi094.RS
