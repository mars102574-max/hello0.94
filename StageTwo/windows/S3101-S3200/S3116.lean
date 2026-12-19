import Direct300.Schedule

namespace Direct300.S3116

def slice : Slice := ⟨11223773364, 11227207893, 36268390353, 36280035363, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214659 := by decide +kernel

def plan : Schedule 11223773364 11227207893 36268390353 36280035363 :=
  .leaf slice bounds.1

end Direct300.S3116
