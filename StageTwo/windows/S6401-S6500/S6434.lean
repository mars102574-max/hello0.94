import Direct300.Schedule

namespace Direct300.S6434

def slice : Slice := ⟨22416467735, 22419793956, 74904344812, 74915988761, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207889 := by decide +kernel

def plan : Schedule 22416467735 22419793956 74904344812 74915988761 :=
  .leaf slice bounds.1

end Direct300.S6434
