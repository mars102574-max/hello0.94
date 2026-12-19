import Direct300.Schedule

namespace Direct300.S3594

def slice : Slice := ⟨12860144500, 12863557230, 41834704861, 41846349869, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213296 := by decide +kernel

def plan : Schedule 12860144500 12863557230 41834704861 41846349869 :=
  .leaf slice bounds.1

end Direct300.S3594
