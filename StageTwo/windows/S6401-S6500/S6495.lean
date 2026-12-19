import Direct300.Schedule

namespace Direct300.S6495

def slice : Slice := ⟨22619326294, 22622651154, 75614625724, 75626269675, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207804 := by decide +kernel

def plan : Schedule 22619326294 22622651154 75614625724 75626269675 :=
  .leaf slice bounds.1

end Direct300.S6495
