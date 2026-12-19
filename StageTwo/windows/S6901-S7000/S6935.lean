import Direct300.Schedule

namespace Direct300.S6935

def slice : Slice := ⟨24080170154, 24083485584, 80737963464, 80749607413, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207215 := by decide +kernel

def plan : Schedule 24080170154 24083485584 80737963464 80749607413 :=
  .leaf slice bounds.1

end Direct300.S6935
