import Direct300.Schedule

namespace Direct300.S3322

def slice : Slice := ⟨11930268923, 11933693640, 38667262296, 38678907304, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214045 := by decide +kernel

def plan : Schedule 11930268923 11933693640 38667262296 38678907304 :=
  .leaf slice bounds.1

end Direct300.S3322
