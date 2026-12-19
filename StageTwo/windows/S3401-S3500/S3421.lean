import Direct300.Schedule

namespace Direct300.S3421

def slice : Slice := ⟨12269095104, 12272515339, 39820118228, 39831763240, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213765 := by decide +kernel

def plan : Schedule 12269095104 12272515339 39820118228 39831763240 :=
  .leaf slice bounds.1

end Direct300.S3421
