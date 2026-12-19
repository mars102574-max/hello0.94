import Direct300.Schedule

namespace Direct300.S6560

def slice : Slice := ⟨22835396120, 22838719543, 76371482437, 76383126384, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207714 := by decide +kernel

def plan : Schedule 22835396120 22838719543 76371482437 76383126384 :=
  .leaf slice bounds.1

end Direct300.S6560
