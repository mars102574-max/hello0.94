import Direct300.Schedule

namespace Direct300.S3046

def slice : Slice := ⟨10983232732, 10986670757, 35453239695, 35464884705, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214877 := by decide +kernel

def plan : Schedule 10983232732 10986670757 35453239695 35464884705 :=
  .leaf slice bounds.1

end Direct300.S3046
