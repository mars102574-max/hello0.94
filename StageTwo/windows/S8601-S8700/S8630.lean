import Direct300.Schedule

namespace Direct300.S8630

def slice : Slice := ⟨29672460255, 29675744606, 100474457706, 100486101656, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205272 := by decide +kernel

def plan : Schedule 29672460255 29675744606 100474457706 100486101656 :=
  .leaf slice bounds.1

end Direct300.S8630
