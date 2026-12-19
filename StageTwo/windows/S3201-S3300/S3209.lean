import Direct300.Schedule

namespace Direct300.S3209

def slice : Slice := ⟨11542975793, 11546405808, 37351376231, 37363021241, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214376 := by decide +kernel

def plan : Schedule 11542975793 11546405808 37351376231 37363021241 :=
  .leaf slice bounds.1

end Direct300.S3209
