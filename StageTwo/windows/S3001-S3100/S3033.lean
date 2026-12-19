import Direct300.Schedule

namespace Direct300.S3033

def slice : Slice := ⟨10938533801, 10941972485, 35301854572, 35313499582, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214918 := by decide +kernel

def plan : Schedule 10938533801 10941972485 35301854572 35313499582 :=
  .leaf slice bounds.1

end Direct300.S3033
