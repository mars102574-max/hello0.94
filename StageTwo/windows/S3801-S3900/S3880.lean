import Direct300.Schedule

namespace Direct300.S3880

def slice : Slice := ⟨13834511544, 13837912690, 45165177556, 45176822567, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212572 := by decide +kernel

def plan : Schedule 13834511544 13837912690 45165177556 45176822567 :=
  .leaf slice bounds.1

end Direct300.S3880
