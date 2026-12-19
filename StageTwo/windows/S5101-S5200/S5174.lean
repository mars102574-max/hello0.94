import Direct300.Schedule

namespace Direct300.S5174

def slice : Slice := ⟨18206194269, 18209552248, 60232968560, 60244612510, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209874 := by decide +kernel

def plan : Schedule 18206194269 18209552248 60232968560 60244612510 :=
  .leaf slice bounds.1

end Direct300.S5174
