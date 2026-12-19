import Direct300.Schedule

namespace Direct300.S1066

def slice : Slice := ⟨4039990806, 4043594275, 12397790120, 12409422093, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 225217 := by decide +kernel

def plan : Schedule 4039990806 4043594275 12397790120 12409422093 :=
  .leaf slice bounds.1

end Direct300.S1066
