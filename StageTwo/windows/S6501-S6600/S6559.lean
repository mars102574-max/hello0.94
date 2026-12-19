import Direct300.Schedule

namespace Direct300.S6559

def slice : Slice := ⟨22832072674, 22835396120, 76359838486, 76371482437, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207716 := by decide +kernel

def plan : Schedule 22832072674 22835396120 76359838486 76371482437 :=
  .leaf slice bounds.1

end Direct300.S6559
