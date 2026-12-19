import Direct300.Schedule

namespace Direct300.S3357

def slice : Slice := ⟨12050106754, 12053529870, 39074837626, 39086482634, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213945 := by decide +kernel

def plan : Schedule 12050106754 12053529870 39074837626 39086482634 :=
  .leaf slice bounds.1

end Direct300.S3357
