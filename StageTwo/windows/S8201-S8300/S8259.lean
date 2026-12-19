import Direct300.Schedule

namespace Direct300.S8259

def slice : Slice := ⟨28452822111, 28456112661, 96154552477, 96166196425, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205660 := by decide +kernel

def plan : Schedule 28452822111 28456112661 96154552477 96166196425 :=
  .leaf slice bounds.1

end Direct300.S8259
