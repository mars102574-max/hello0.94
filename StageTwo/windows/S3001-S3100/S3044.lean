import Direct300.Schedule

namespace Direct300.S3044

def slice : Slice := ⟨10976356531, 10979794656, 35429949676, 35441594683, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214883 := by decide +kernel

def plan : Schedule 10976356531 10979794656 35429949676 35441594683 :=
  .leaf slice bounds.1

end Direct300.S3044
