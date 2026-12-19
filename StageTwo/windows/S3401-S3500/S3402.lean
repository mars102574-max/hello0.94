import Direct300.Schedule

namespace Direct300.S3402

def slice : Slice := ⟨12204102161, 12207523245, 39598863051, 39610508061, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213818 := by decide +kernel

def plan : Schedule 12204102161 12207523245 39598863051 39610508061 :=
  .leaf slice bounds.1

end Direct300.S3402
