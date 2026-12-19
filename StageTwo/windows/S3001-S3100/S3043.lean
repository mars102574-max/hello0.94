import Direct300.Schedule

namespace Direct300.S3043

def slice : Slice := ⟨10972918354, 10976356531, 35418304666, 35429949676, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214887 := by decide +kernel

def plan : Schedule 10972918354 10976356531 35418304666 35429949676 :=
  .leaf slice bounds.1

end Direct300.S3043
