import Psi094.Quarter.Ratio

/-! The derivative identity determines both values at the removable
singularities. Reflection about 1/2 reduces the neighborhoods to one form. -/
namespace Psi094.Quarter
open Real Zeta.RiemannSiegel
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem first : correction (1/4) = 1/2 := by
  have h := cos_mul_iteratedDeriv_one (1/4)
  rw [show 2*π*(1/4)=π/2 by ring,
    show 2*π*((1/4)^2-1/4-1/16)=-(π/2) by ring,
    Real.cos_pi_div_two,Real.sin_neg,Real.sin_pi_div_two,zero_mul] at h
  apply mul_left_cancel₀ Real.pi_pos.ne'
  linarith only [h]

theorem third : correction (3/4) = 1/2 := by
  have h := cos_mul_iteratedDeriv_one (3/4)
  rw [show 2*π*(3/4)=π/2+π by ring,
    show 2*π*((3/4)^2-3/4-1/16)=-(π/2) by ring,
    Real.cos_add_pi,Real.cos_pi_div_two,Real.sin_neg,Real.sin_add_pi,
    Real.sin_pi_div_two,neg_zero,zero_mul] at h
  apply mul_left_cancel₀ Real.pi_pos.ne'
  linarith only [h]

theorem near {p : ℝ} (hx : |p-1/4| ≤ 1/1540) :
    |(3/4-p+1/2^21) - correction p| ≤ 94/10^8 := by
  rw [show 3/4-p = 1/2-(p-1/4) by ring]
  apply ratio hx
  · intro h
    rw [sub_eq_zero.mp h,first]
  · have h := cos_mul_correction p
    rw [show 2*π*p=π/2+2*π*(p-1/4) by ring,
      show 2*π*(p^2-p-1/16)=-(π/2+(1/2-(p-1/4))*(2*π*(p-1/4))) by ring,
      Real.cos_neg,Real.cos_add,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two] at h
    simpa only [zero_mul,one_mul,zero_sub,neg_mul,neg_inj] using h

theorem far {p : ℝ} (hx : |3/4-p| ≤ 1/1540) :
    |(p-1/4+1/2^21) - correction p| ≤ 94/10^8 := by
  rw [show p-1/4 = 1/2-(3/4-p) by ring]
  apply ratio hx
  · intro h
    rw [← sub_eq_zero.mp h,third]
  · have h := cos_mul_correction p
    rw [show 2*π*p=2*π-(π/2+2*π*(3/4-p)) by ring,
      show 2*π*(p^2-p-1/16)=-(π/2+(1/2-(3/4-p))*(2*π*(3/4-p))) by ring,
      Real.cos_two_pi_sub,Real.cos_neg,Real.cos_add,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two] at h
    simpa only [zero_mul,one_mul,zero_sub,neg_mul,neg_inj] using h

#print axioms near
#print axioms far
end Psi094.Quarter
