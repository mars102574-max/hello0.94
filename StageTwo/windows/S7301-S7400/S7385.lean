import Direct300.Schedule

namespace Direct300.S7385

def slice : Slice := ⟨25570071506, 25573377942, 85977740695, 85989384645, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206653 := by decide +kernel

def plan : Schedule 25570071506 25573377942 85977740695 85989384645 :=
  .leaf slice bounds.1

end Direct300.S7385
