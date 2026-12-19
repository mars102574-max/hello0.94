import Direct300.Schedule

namespace Direct300.S0692

def slice : Slice := ⟨2679430575, 2683108464, 8047433483, 8059065453, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229869 := by decide +kernel

def plan : Schedule 2679430575 2683108464 8047433483 8059065453 :=
  .leaf slice bounds.1

end Direct300.S0692
