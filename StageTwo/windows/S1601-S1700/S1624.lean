import Direct300.Schedule

namespace Direct300.S1624

def slice : Slice := ⟨6031520744, 6035058378, 18894036287, 18905681297, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221103 := by decide +kernel

def plan : Schedule 6031520744 6035058378 18894036287 18905681297 :=
  .leaf slice bounds.1

end Direct300.S1624
