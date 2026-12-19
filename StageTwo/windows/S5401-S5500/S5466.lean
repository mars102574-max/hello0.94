import Direct300.Schedule

namespace Direct300.S5466

def slice : Slice := ⟨19185540247, 19188890170, 63633001786, 63644645735, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209371 := by decide +kernel

def plan : Schedule 19185540247 19188890170 63633001786 63644645735 :=
  .leaf slice bounds.1

end Direct300.S5466
