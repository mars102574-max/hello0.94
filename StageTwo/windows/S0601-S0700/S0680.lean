import Direct300.Schedule

namespace Direct300.S0680

def slice : Slice := ⟨2635275979, 2638956943, 7907849848, 7919481816, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 230061 := by decide +kernel

def plan : Schedule 2635275979 2638956943 7907849848 7919481816 :=
  .leaf slice bounds.1

end Direct300.S0680
