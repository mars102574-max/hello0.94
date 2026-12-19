import Direct300.Schedule

namespace Direct300.S6582

def slice : Slice := ⟨22908506368, 22911829309, 76627649324, 76639293273, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207684 := by decide +kernel

def plan : Schedule 22908506368 22911829309 76627649324 76639293273 :=
  .leaf slice bounds.1

end Direct300.S6582
