import Direct300.Schedule

namespace Direct300.S3035

def slice : Slice := ⟨10945411117, 10948849699, 35325144590, 35336789598, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214912 := by decide +kernel

def plan : Schedule 10945411117 10948849699 35325144590 35336789598 :=
  .leaf slice bounds.1

end Direct300.S3035
