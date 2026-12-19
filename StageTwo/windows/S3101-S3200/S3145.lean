import Direct300.Schedule

namespace Direct300.S3145

def slice : Slice := ⟨11323354749, 11326787855, 36606095628, 36617740638, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214570 := by decide +kernel

def plan : Schedule 11323354749 11326787855 36606095628 36617740638 :=
  .leaf slice bounds.1

end Direct300.S3145
