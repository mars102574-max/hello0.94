import Direct300.Schedule

namespace Direct300.S6987

def slice : Slice := ⟨24252545177, 24255859536, 81343448832, 81355092781, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207148 := by decide +kernel

def plan : Schedule 24252545177 24255859536 81343448832 81355092781 :=
  .leaf slice bounds.1

end Direct300.S6987
