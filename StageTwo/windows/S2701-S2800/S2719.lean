import Direct300.Schedule

namespace Direct300.S2719

def slice : Slice := ⟨9856175104, 9859630707, 31645321610, 31656966621, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215976 := by decide +kernel

def plan : Schedule 9856175104 9859630707 31645321610 31656966621 :=
  .leaf slice bounds.1

end Direct300.S2719
