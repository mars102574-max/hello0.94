import Direct300.Schedule

namespace Direct300.S3118

def slice : Slice := ⟨11230642373, 11234076804, 36291680373, 36303325384, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214652 := by decide +kernel

def plan : Schedule 11230642373 11234076804 36291680373 36303325384 :=
  .leaf slice bounds.1

end Direct300.S3118
