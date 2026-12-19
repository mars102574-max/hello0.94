import Direct300.Schedule

namespace Direct300.S6431

def slice : Slice := ⟨22406488937, 22409815225, 74869412962, 74881056911, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207893 := by decide +kernel

def plan : Schedule 22406488937 22409815225 74869412962 74881056911 :=
  .leaf slice bounds.1

end Direct300.S6431
