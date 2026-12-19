import Psi094.RS.Compare
import Psi094.RS.Check

/-! The inequalities hold simultaneously on the entire interval.
The radius calculation controls the rational residual. The second
allowance accounts for the use of the exact circular constant and
the untruncated sinc derivatives in the same expression. -/
namespace Psi094.RS.Test
open Real Poly
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

variable {z : ℝ}

theorem residual0 (h : |z| ≤ 1) :
    |a0 (π/2) z - d (π/2) 0 z * val z p0| ≤ 1/10^16 := by
  have t := (an0 h).sub ((dn0 h).mul (Near.same (certain z p0 size0 h)))
  have he := certain z E0 check0 h
  simp only [E0,val_sub,val_mul] at he
  exact t.finish he (by norm_num)

theorem residual1 (h : |z| ≤ 1) :
    |a1 (π/2) z - (d (π/2) 0 z * val z p1 + d (π/2) 1 z * val z p0)| ≤ 1/10^15 := by
  have t := (an1 h).sub (((dn0 h).mul (Near.same (certain z p1 size1 h))).add
    ((dn1 h).mul (Near.same (certain z p0 size0 h))))
  have he := certain z E1 check1 h
  simp only [E1,val_sub,val_mul,val_plus] at he
  exact t.finish he (by norm_num)

theorem residual2 (h : |z| ≤ 1) :
    |a2 (π/2) z - (d (π/2) 0 z * val z p2 + 2*(d (π/2) 1 z * val z p1)
      + d (π/2) 2 z * val z p0)| ≤ 1/10^13 := by
  have t0 := (dn0 h).mul (Near.same (certain z p2 size2 h))
  have t1 := (Near.same (by norm_num : |(2:ℝ)| ≤ 2)).mul
    ((dn1 h).mul (Near.same (certain z p1 size1 h)))
  have t2 := (dn2 h).mul (Near.same (certain z p0 size0 h))
  have t := (an2 h).sub ((t0.add t1).add t2)
  have he := certain z E2 check2 h
  simp only [E2,val_sub,val_mul,val_plus,val_scale,Rat.cast_ofNat] at he
  exact t.finish he (by norm_num)

theorem residual3 (h : |z| ≤ 1) :
    |a3 (π/2) z - (d (π/2) 0 z * val z p3 + 3*(d (π/2) 1 z * val z p2)
      + 3*(d (π/2) 2 z * val z p1) + d (π/2) 3 z * val z p0)| ≤ 1/10^12 := by
  have u := Near.same (by norm_num : |(3:ℝ)| ≤ 3)
  have t0 := (dn0 h).mul (Near.same (certain z p3 size3 h))
  have t1 := u.mul ((dn1 h).mul (Near.same (certain z p2 size2 h)))
  have t2 := u.mul ((dn2 h).mul (Near.same (certain z p1 size1 h)))
  have t3 := (dn3 h).mul (Near.same (certain z p0 size0 h))
  have t := (an3 h).sub (((t0.add t1).add t2).add t3)
  have he := certain z E3 check3 h
  simp only [E3,val_sub,val_mul,val_plus,val_scale,Rat.cast_ofNat] at he
  exact t.finish he (by norm_num)

#print axioms residual0
#print axioms residual3
end
end Psi094.RS.Test

