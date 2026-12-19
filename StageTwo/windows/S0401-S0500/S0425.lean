import Direct300.Schedule

namespace Direct300.S0425

def slice : Slice := ⟨1686728527, 1690494033, 4941697597, 4953329566, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235345 := by decide +kernel

def plan : Schedule 1686728527 1690494033 4941697597 4953329566 :=
  .leaf slice bounds.1

end Direct300.S0425
