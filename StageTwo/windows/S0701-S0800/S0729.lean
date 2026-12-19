import Direct300.Schedule

namespace Direct300.S0729

def slice : Slice := ⟨2815346530, 2819015290, 8477816359, 8489448330, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229298 := by decide +kernel

def plan : Schedule 2815346530 2819015290 8477816359 8489448330 :=
  .leaf slice bounds.1

end Direct300.S0729
