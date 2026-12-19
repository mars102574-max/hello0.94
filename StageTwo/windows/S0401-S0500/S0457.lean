import Direct300.Schedule

namespace Direct300.S0457

def slice : Slice := ⟨1807015730, 1810767934, 5313920623, 5325552592, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234513 := by decide +kernel

def plan : Schedule 1807015730 1810767934 5313920623 5325552592 :=
  .leaf slice bounds.1

end Direct300.S0457
