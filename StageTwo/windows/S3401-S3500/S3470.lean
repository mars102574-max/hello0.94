import Direct300.Schedule

namespace Direct300.S3470

def slice : Slice := ⟨12436634464, 12440052532, 40390723690, 40402368700, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213630 := by decide +kernel

def plan : Schedule 12436634464 12440052532 40390723690 40402368700 :=
  .leaf slice bounds.1

end Direct300.S3470
