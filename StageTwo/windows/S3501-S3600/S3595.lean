import Direct300.Schedule

namespace Direct300.S3595

def slice : Slice := ⟨12863557230, 12866969918, 41846349869, 41857994880, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213293 := by decide +kernel

def plan : Schedule 12863557230 12866969918 41846349869 41857994880 :=
  .leaf slice bounds.1

end Direct300.S3595
