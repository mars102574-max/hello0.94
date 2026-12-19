import Direct300.Schedule

namespace Direct300.S3127

def slice : Slice := ⟨11261550475, 11264984463, 36396485458, 36408130469, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214625 := by decide +kernel

def plan : Schedule 11261550475 11264984463 36396485458 36408130469 :=
  .leaf slice bounds.1

end Direct300.S3127
