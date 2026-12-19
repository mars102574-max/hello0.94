import Direct300.Schedule

namespace Direct300.S7386

def slice : Slice := ⟨25573377942, 25576684358, 85989384645, 86001028594, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206651 := by decide +kernel

def plan : Schedule 25573377942 25576684358 85989384645 86001028594 :=
  .leaf slice bounds.1

end Direct300.S7386
