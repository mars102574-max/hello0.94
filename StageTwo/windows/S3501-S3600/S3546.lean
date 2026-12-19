import Direct300.Schedule

namespace Direct300.S3546

def slice : Slice := ⟨12696283545, 12699698317, 41275744407, 41287389416, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213424 := by decide +kernel

def plan : Schedule 12696283545 12699698317 41275744407 41287389416 :=
  .leaf slice bounds.1

end Direct300.S3546
