import Direct300.Schedule

namespace Direct300.S6583

def slice : Slice := ⟨22911829309, 22915152228, 76639293273, 76650937222, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207683 := by decide +kernel

def plan : Schedule 22911829309 22915152228 76639293273 76650937222 :=
  .leaf slice bounds.1

end Direct300.S6583
