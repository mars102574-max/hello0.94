import Direct300.Schedule

namespace Direct300.S3454

def slice : Slice := ⟨12381939400, 12385358171, 40204403542, 40216048549, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213674 := by decide +kernel

def plan : Schedule 12381939400 12385358171 40204403542 40216048549 :=
  .leaf slice bounds.1

end Direct300.S3454
