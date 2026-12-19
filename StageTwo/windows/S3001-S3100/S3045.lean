import Direct300.Schedule

namespace Direct300.S3045

def slice : Slice := ⟨10979794656, 10983232732, 35441594683, 35453239695, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214880 := by decide +kernel

def plan : Schedule 10979794656 10983232732 35441594683 35453239695 :=
  .leaf slice bounds.1

end Direct300.S3045
