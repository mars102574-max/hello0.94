import Direct300.Schedule

namespace Direct300.S7167

def slice : Slice := ⟨24848802300, 24852113017, 83439359725, 83451003675, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206920 := by decide +kernel

def plan : Schedule 24848802300 24852113017 83439359725 83451003675 :=
  .leaf slice bounds.1

end Direct300.S7167
