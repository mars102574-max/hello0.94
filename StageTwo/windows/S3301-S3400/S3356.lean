import Direct300.Schedule

namespace Direct300.S3356

def slice : Slice := ⟨12046683593, 12050106754, 39063192619, 39074837626, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213948 := by decide +kernel

def plan : Schedule 12046683593 12050106754 39063192619 39074837626 :=
  .leaf slice bounds.1

end Direct300.S3356
