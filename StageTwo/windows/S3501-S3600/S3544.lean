import Direct300.Schedule

namespace Direct300.S3544

def slice : Slice := ⟨12689453872, 12692868730, 41252454389, 41264099399, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213429 := by decide +kernel

def plan : Schedule 12689453872 12692868730 41252454389 41264099399 :=
  .leaf slice bounds.1

end Direct300.S3544
