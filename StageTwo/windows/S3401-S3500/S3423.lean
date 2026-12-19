import Direct300.Schedule

namespace Direct300.S3423

def slice : Slice := ⟨12275935529, 12279355674, 39843408249, 39855053256, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213760 := by decide +kernel

def plan : Schedule 12275935529 12279355674 39843408249 39855053256 :=
  .leaf slice bounds.1

end Direct300.S3423
