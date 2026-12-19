import Direct300.Schedule

namespace Direct300.S3455

def slice : Slice := ⟨12385358171, 12388776899, 40216048549, 40227693559, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213671 := by decide +kernel

def plan : Schedule 12385358171 12388776899 40216048549 40227693559 :=
  .leaf slice bounds.1

end Direct300.S3455
