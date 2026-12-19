import Direct300.Schedule

namespace Direct300.S8492

def slice : Slice := ⟨29219062423, 29222349045, 98867592689, 98879236636, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205414 := by decide +kernel

def plan : Schedule 29219062423 29222349045 98867592689 98879236636 :=
  .leaf slice bounds.1

end Direct300.S8492
