import Psi094.RS.Jet
import Zeta.RiemannSiegel.Linear

/-! Both quarters give the same regularized product. The dense-set
argument proves the identity at the two removable singularities as
well, before differentiating the identity three times. -/
namespace Psi094.RS
open Real Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def rad := π/2
def atP (c h : ℝ) (j : ℕ) (z : ℝ) :=
  h^j * iteratedDeriv j correction (c+h*z)

def Branch (c h : ℝ) : Prop := (c=1/4 ∧ h=1/4) ∨ (c=3/4 ∧ h= -1/4)

variable {c h : ℝ}

theorem step (c h : ℝ) : Derivs (atP c h) := by
  constructor
  intro j z
  have ht : HasDerivAt (fun u : ℝ => c+h*u) h z := by
    simpa using (((hasDerivAt_id' z).const_mul h).const_add c)
  have hq := (differentiable_iteratedDeriv_correction j (c+h*z)).hasDerivAt
  unfold atP
  rw [iteratedDeriv_succ,pow_succ]
  convert (hq.comp z ht).const_mul (h^j) using 1
  · rfl
  ring

theorem branch_sine (hb : Branch c h) (z : ℝ) :
    sin (b rad z)*correction (c+h*z) = sin (w rad z) := by
  have hc := cos_mul_correction (c+h*z)
  have first : 2*π*((c+h*z)^2 - (c+h*z) - 1/16) = -(π/2+w rad z) := by
    unfold w a b rad
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have second : cos (2*π*(c+h*z)) = -sin (b rad z) := by
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show 2*π*(1/4+1/4*z) = b rad z + π/2 by unfold b rad;ring,cos_add_pi_div_two]
    · rw [show 2*π*(3/4 + -1/4*z) = -b rad z + π/2 + π by unfold b rad;ring,
        cos_add_pi,cos_add_pi_div_two,sin_neg,neg_neg]
  rw [first,second,cos_neg,add_comm (π/2),cos_add_pi_div_two,neg_mul,neg_inj] at hc
  exact hc

theorem regular (hb : Branch c h) (z : ℝ) :
    d rad 0 z*atP c h 0 z = a0 rad z := by
  have hq : Set.EqOn (d rad 0 * atP c h 0) (a0 rad) ({0}ᶜ : Set ℝ) := by
    intro x hx
    have hne : x ≠ 0 := hx
    rw [Pi.mul_apply,d,atP,pow_zero,pow_zero,one_mul,one_mul,iteratedDeriv_zero,a0,f]
    apply mul_left_cancel₀ (show b rad x ≠ 0 by unfold b rad;exact mul_ne_zero (by positivity) hne)
    rw [← mul_assoc,S_mul,branch_sine hb,← mul_assoc,mul_comm (b rad x),← S_mul (w rad x)]
    rfl
  have h1 : Continuous (d rad 0) := continuous_iff_continuousAt.mpr
    fun u => (d_diff rad u 0).continuousAt
  have h2 : Continuous (atP c h 0) := continuous_iff_continuousAt.mpr
    fun u => ((step c h).step 0 u).continuousAt
  have h3 : Continuous (a0 rad) := continuous_iff_continuousAt.mpr
    fun u => (a0_diff rad u).continuousAt
  apply hq.closure (h1.mul h2) h3
  rw [(dense_compl_singleton (0:ℝ)).closure_eq]
  exact Set.mem_univ _

theorem locate {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ c h z : ℝ, Branch c h ∧ |z| ≤ 1 ∧ p = c+h*z := by
  by_cases he : p ≤ 1/2
  · exact ⟨1/4,1/4,4*p-1,Or.inl ⟨rfl,rfl⟩,abs_le.mpr ⟨by linarith,by linarith⟩,by ring⟩
  exact ⟨3/4,-1/4,3-4*p,Or.inr ⟨rfl,rfl⟩,abs_le.mpr ⟨by linarith,by linarith⟩,by ring⟩

#print axioms step
#print axioms regular
#print axioms locate
end
end Psi094.RS

