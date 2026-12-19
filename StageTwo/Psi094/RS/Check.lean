import Psi094.RS.SeriesPoly

/-! Rational certificates for the normalized equations. All norms
use the complete coefficient list, including every high power. -/
namespace Psi094.RS.Test
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

theorem check0 : Poly.radius E0 ≤ 1/10^17 := by decide +kernel
theorem check1 : Poly.radius E1 ≤ 1/10^16 := by decide +kernel
theorem check2 : Poly.radius E2 ≤ 1/10^14 := by decide +kernel
theorem check3 : Poly.radius E3 ≤ 1/10^13 := by decide +kernel

#print axioms check0
#print axioms check1
#print axioms check2
#print axioms check3
end Psi094.RS.Test

