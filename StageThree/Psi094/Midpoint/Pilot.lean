import Psi094.Midpoint.Segment
import Psi094.Stage2.Narrow

/-! The actual uppermost 172 rows meet the segment interface for W4. -/
namespace Psi094.Midpoint
open Psi094.Stage2.Narrow
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem last48 : Segment (4/1048576) 37499999952 37500000000 boxes := by
  have h := of_rows (k:=4) (d:=d) (by decide) (by decide : 37499999952 ≤ 37500000000)
    verified (by
      intro p hp
      obtain ⟨h1,_,h2,h3⟩ := all_narrow p hp
      exact ⟨h1,h3,h2⟩)
  simpa only [boxes,d,Nat.cast_ofNat] using h

theorem with_last48 {xs : List Buthe.ZeroBox}
    (h : Segment (4/1048576) 1146 37499999952 xs) :
    Segment (4/1048576) 1146 37500000000 (xs++boxes) :=
  h.append last48

#print axioms last48
end Psi094.Midpoint
