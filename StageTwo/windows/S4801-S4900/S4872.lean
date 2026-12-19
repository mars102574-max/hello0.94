import Direct300.Schedule

namespace Direct300.S4872

def slice : Slice := ⟨17190755883, 17194122729, 56716495838, 56728139787, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210428 := by decide +kernel

def plan : Schedule 17190755883 17194122729 56716495838 56728139787 :=
  .leaf slice bounds.1

end Direct300.S4872
