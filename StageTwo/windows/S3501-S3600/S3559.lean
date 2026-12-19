import Direct300.Schedule

namespace Direct300.S3559

def slice : Slice := ⟨12740672245, 12744086461, 41427129530, 41438774540, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213389 := by decide +kernel

def plan : Schedule 12740672245 12744086461 41427129530 41438774540 :=
  .leaf slice bounds.1

end Direct300.S3559
