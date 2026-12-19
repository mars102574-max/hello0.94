import Direct300.Schedule

namespace Direct300.S0838

def slice : Slice := ⟨3213900704, 3217545257, 9745701046, 9757333017, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227785 := by decide +kernel

def plan : Schedule 3213900704 3217545257 9745701046 9757333017 :=
  .leaf slice bounds.1

end Direct300.S0838
