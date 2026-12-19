import Direct300.Schedule

namespace Direct300.S7738

def slice : Slice := ⟨26736063098, 26739362885, 90088054834, 90099698787, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206237 := by decide +kernel

def plan : Schedule 26736063098 26739362885 90088054834 90099698787 :=
  .leaf slice bounds.1

end Direct300.S7738
