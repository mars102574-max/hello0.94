import Direct300.Schedule

namespace Direct300.S3130

def slice : Slice := ⟨11271852290, 11275286131, 36431420486, 36443065496, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214616 := by decide +kernel

def plan : Schedule 11271852290 11275286131 36431420486 36443065496 :=
  .leaf slice bounds.1

end Direct300.S3130
