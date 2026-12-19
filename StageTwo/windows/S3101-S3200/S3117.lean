import Direct300.Schedule

namespace Direct300.S3117

def slice : Slice := ⟨11227207893, 11230642373, 36280035363, 36291680373, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214655 := by decide +kernel

def plan : Schedule 11227207893 11230642373 36280035363 36291680373 :=
  .leaf slice bounds.1

end Direct300.S3117
