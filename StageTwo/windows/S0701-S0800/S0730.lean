import Direct300.Schedule

namespace Direct300.S0730

def slice : Slice := ⟨2819015290, 2822683810, 8489448330, 8501080299, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229283 := by decide +kernel

def plan : Schedule 2819015290 2822683810 8489448330 8501080299 :=
  .leaf slice bounds.1

end Direct300.S0730
