import Direct300.Schedule

namespace Direct300.S6578

def slice : Slice := ⟨22895214385, 22898537413, 76581073526, 76592717473, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207690 := by decide +kernel

def plan : Schedule 22895214385 22898537413 76581073526 76592717473 :=
  .leaf slice bounds.1

end Direct300.S6578
