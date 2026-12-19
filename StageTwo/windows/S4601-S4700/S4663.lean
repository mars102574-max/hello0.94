import Direct300.Schedule

namespace Direct300.S4663

def slice : Slice := ⟨16486408554, 16489781894, 54282910414, 54294554362, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210834 := by decide +kernel

def plan : Schedule 16486408554 16489781894 54282910414 54294554362 :=
  .leaf slice bounds.1

end Direct300.S4663
