import Direct300.Schedule

namespace Direct300.S4093

def slice : Slice := ⟨14558095050, 14561488156, 47645564565, 47657209575, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212070 := by decide +kernel

def plan : Schedule 14558095050 14561488156 47645564565 47657209575 :=
  .leaf slice bounds.1

end Direct300.S4093
