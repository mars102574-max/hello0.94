import Direct300.Schedule

namespace Direct300.S5175

def slice : Slice := ⟨18209552248, 18212910198, 60244612510, 60256256460, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209872 := by decide +kernel

def plan : Schedule 18209552248 18212910198 60244612510 60256256460 :=
  .leaf slice bounds.1

end Direct300.S5175
