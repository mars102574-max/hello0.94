import Direct300.Schedule

namespace Direct300.S7387

def slice : Slice := ⟨25576684358, 25579990755, 86001028594, 86012672543, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206650 := by decide +kernel

def plan : Schedule 25576684358 25579990755 86001028594 86012672543 :=
  .leaf slice bounds.1

end Direct300.S7387
