import Direct300.Schedule

namespace Direct300.S3294

def slice : Slice := ⟨11834358102, 11837784113, 38341202032, 38352847040, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214126 := by decide +kernel

def plan : Schedule 11834358102 11837784113 38341202032 38352847040 :=
  .leaf slice bounds.1

end Direct300.S3294
