import Direct300.Schedule

namespace Direct300.S6433

def slice : Slice := ⟨22413141491, 22416467735, 74892700860, 74904344812, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207891 := by decide +kernel

def plan : Schedule 22413141491 22416467735 74892700860 74904344812 :=
  .leaf slice bounds.1

end Direct300.S6433
