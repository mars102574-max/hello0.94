import Direct300.Schedule

namespace Direct300.S7245

def slice : Slice := ⟨25106978487, 25110287656, 84347587780, 84359231730, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206824 := by decide +kernel

def plan : Schedule 25106978487 25110287656 84347587780 84359231730 :=
  .leaf slice bounds.1

end Direct300.S7245
