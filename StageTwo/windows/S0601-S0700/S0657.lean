import Direct300.Schedule

namespace Direct300.S0657

def slice : Slice := ⟨2550541464, 2554228492, 7640314548, 7651946516, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 230440 := by decide +kernel

def plan : Schedule 2550541464 2554228492 7640314548 7651946516 :=
  .leaf slice bounds.1

end Direct300.S0657
