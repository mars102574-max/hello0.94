import Direct300.Schedule

namespace Direct300.S0618

def slice : Slice := ⟨2406533026, 2410230888, 7186667732, 7198299701, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231117 := by decide +kernel

def plan : Schedule 2406533026 2410230888 7186667732 7198299701 :=
  .leaf slice bounds.1

end Direct300.S0618
