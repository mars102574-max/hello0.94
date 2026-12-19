import Direct300.Schedule

namespace Direct300.S7168

def slice : Slice := ⟨24852113017, 24855423713, 83451003675, 83462647623, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206919 := by decide +kernel

def plan : Schedule 24852113017 24855423713 83451003675 83462647623 :=
  .leaf slice bounds.1

end Direct300.S7168
