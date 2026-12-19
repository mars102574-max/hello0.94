import Direct300.Schedule

namespace Direct300.S0681

def slice : Slice := ⟨2638956943, 2642637649, 7919481816, 7931113788, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 230045 := by decide +kernel

def plan : Schedule 2638956943 2642637649 7919481816 7931113788 :=
  .leaf slice bounds.1

end Direct300.S0681
