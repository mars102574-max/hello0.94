import Direct300.Schedule

namespace Direct300.S3034

def slice : Slice := ⟨10941972485, 10945411117, 35313499582, 35325144590, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214915 := by decide +kernel

def plan : Schedule 10941972485 10945411117 35313499582 35325144590 :=
  .leaf slice bounds.1

end Direct300.S3034
