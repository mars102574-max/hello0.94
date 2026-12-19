import Direct300.Schedule

namespace Direct300.S6747

def slice : Slice := ⟨23456498101, 23459817478, 78548900976, 78560544924, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207462 := by decide +kernel

def plan : Schedule 23456498101 23459817478 78548900976 78560544924 :=
  .leaf slice bounds.1

end Direct300.S6747
