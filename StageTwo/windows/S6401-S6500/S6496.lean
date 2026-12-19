import Direct300.Schedule

namespace Direct300.S6496

def slice : Slice := ⟨22622651154, 22625975991, 75626269675, 75637913625, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207803 := by decide +kernel

def plan : Schedule 22622651154 22625975991 75626269675 75637913625 :=
  .leaf slice bounds.1

end Direct300.S6496
