import Direct300.Schedule

namespace Direct300.S0731

def slice : Slice := ⟨2822683810, 2826352091, 8501080299, 8512712270, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229268 := by decide +kernel

def plan : Schedule 2822683810 2826352091 8501080299 8512712270 :=
  .leaf slice bounds.1

end Direct300.S0731
