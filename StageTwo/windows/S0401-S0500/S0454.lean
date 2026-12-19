import Direct300.Schedule

namespace Direct300.S0454

def slice : Slice := ⟨1795756713, 1799510120, 5279024714, 5290656683, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234588 := by decide +kernel

def plan : Schedule 1795756713 1799510120 5279024714 5290656683 :=
  .leaf slice bounds.1

end Direct300.S0454
