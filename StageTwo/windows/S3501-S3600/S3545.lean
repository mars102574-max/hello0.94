import Direct300.Schedule

namespace Direct300.S3545

def slice : Slice := ⟨12692868730, 12696283545, 41264099399, 41275744407, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213426 := by decide +kernel

def plan : Schedule 12692868730 12696283545 41264099399 41275744407 :=
  .leaf slice bounds.1

end Direct300.S3545
