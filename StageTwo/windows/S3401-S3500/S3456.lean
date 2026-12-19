import Direct300.Schedule

namespace Direct300.S3456

def slice : Slice := ⟨12388776899, 12392195583, 40227693559, 40239338571, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213668 := by decide +kernel

def plan : Schedule 12388776899 12392195583 40227693559 40239338571 :=
  .leaf slice bounds.1

end Direct300.S3456
