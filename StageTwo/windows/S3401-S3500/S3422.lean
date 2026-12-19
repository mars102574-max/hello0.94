import Direct300.Schedule

namespace Direct300.S3422

def slice : Slice := ⟨12272515339, 12275935529, 39831763240, 39843408249, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213762 := by decide +kernel

def plan : Schedule 12272515339 12275935529 39831763240 39843408249 :=
  .leaf slice bounds.1

end Direct300.S3422
