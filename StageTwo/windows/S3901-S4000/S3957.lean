import Direct300.Schedule

namespace Direct300.S3957

def slice : Slice := ⟨14096286853, 14099685038, 46061843283, 46073488293, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212387 := by decide +kernel

def plan : Schedule 14096286853 14099685038 46061843283 46073488293 :=
  .leaf slice bounds.1

end Direct300.S3957
