import Direct300.Schedule

namespace Direct300.S7217

def slice : Slice := ⟨25014313739, 25017623461, 84021557196, 84033201145, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206858 := by decide +kernel

def plan : Schedule 25014313739 25017623461 84021557196 84033201145 :=
  .leaf slice bounds.1

end Direct300.S7217
