import Direct300.Schedule

namespace Direct300.S3123

def slice : Slice := ⟨11247814033, 11251248217, 36349905420, 36361550428, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214637 := by decide +kernel

def plan : Schedule 11247814033 11251248217 36349905420 36361550428 :=
  .leaf slice bounds.1

end Direct300.S3123
