import Direct300.Schedule

namespace Direct300.S4213

def slice : Slice := ⟨14965008634, 14968397407, 49042965699, 49054610705, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 211799 := by decide +kernel

def plan : Schedule 14965008634 14968397407 49042965699 49054610705 :=
  .leaf slice bounds.1

end Direct300.S4213
