import Direct300.Schedule

namespace Direct300.S6320

def slice : Slice := ⟨22037130508, 22040459311, 73576934580, 73588578527, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208051 := by decide +kernel

def plan : Schedule 22037130508 22040459311 73576934580 73588578527 :=
  .leaf slice bounds.1

end Direct300.S6320
