import Direct300.Schedule

namespace Direct300.S5587

def slice : Slice := ⟨19590688057, 19594034778, 65041919666, 65053563615, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209171 := by decide +kernel

def plan : Schedule 19590688057 19594034778 65041919666 65053563615 :=
  .leaf slice bounds.1

end Direct300.S5587
