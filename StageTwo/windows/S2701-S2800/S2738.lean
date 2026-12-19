import Direct300.Schedule

namespace Direct300.S2738

def slice : Slice := ⟨9921821786, 9925276305, 31866576790, 31878221798, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215908 := by decide +kernel

def plan : Schedule 9921821786 9925276305 31866576790 31878221798 :=
  .leaf slice bounds.1

end Direct300.S2738
