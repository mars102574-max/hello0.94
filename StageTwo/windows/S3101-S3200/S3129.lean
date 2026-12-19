import Direct300.Schedule

namespace Direct300.S3129

def slice : Slice := ⟨11268418401, 11271852290, 36419775476, 36431420486, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214619 := by decide +kernel

def plan : Schedule 11268418401 11271852290 36419775476 36431420486 :=
  .leaf slice bounds.1

end Direct300.S3129
