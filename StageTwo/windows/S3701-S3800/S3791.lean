import Direct300.Schedule

namespace Direct300.S3791

def slice : Slice := ⟨13531652614, 13535057262, 44128771720, 44140416728, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212791 := by decide +kernel

def plan : Schedule 13531652614 13535057262 44128771720 44140416728 :=
  .leaf slice bounds.1

end Direct300.S3791
