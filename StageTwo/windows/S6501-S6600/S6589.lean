import Direct300.Schedule

namespace Direct300.S6589

def slice : Slice := ⟨22931766496, 22935089284, 76709156970, 76720800919, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207675 := by decide +kernel

def plan : Schedule 22931766496 22935089284 76709156970 76720800919 :=
  .leaf slice bounds.1

end Direct300.S6589
