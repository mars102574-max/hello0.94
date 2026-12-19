import Direct300.Schedule

namespace Direct300.S6527

def slice : Slice := ⟨22725710796, 22729034946, 75987232106, 75998876054, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207760 := by decide +kernel

def plan : Schedule 22725710796 22729034946 75987232106 75998876054 :=
  .leaf slice bounds.1

end Direct300.S6527
