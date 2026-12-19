import Main
import Lean.Util.CollectAxioms

namespace Psi094.Verified
set_option autoImplicit false

/-- The final statement is written out to fix the function, range and constant. -/
theorem psi094 :
    ∀ x : ℝ, 11 < x → x ≤ (10:ℝ)^19 →
      |Chebyshev.psi x - x| ≤ (47/50 : ℝ) * Real.sqrt x := by
  simpa only [Buthe.PsiBoundOn, Nat.cast_ofNat, Nat.cast_pow] using StageThree.main

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``StageThree.main, ``psi094] do
    for used in (← Lean.collectAxioms name) do
      unless allowed.contains used do
        throwError "Unexpected axiom {used} in {name}"

#print axioms psi094
end Psi094.Verified
