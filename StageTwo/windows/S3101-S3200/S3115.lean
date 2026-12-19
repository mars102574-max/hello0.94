import Direct300.Schedule

namespace Direct300.S3115

def slice : Slice := ⟨11220338786, 11223773364, 36256745346, 36268390353, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214662 := by decide +kernel

def plan : Schedule 11220338786 11223773364 36256745346 36268390353 :=
  .leaf slice bounds.1

end Direct300.S3115
