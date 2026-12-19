import Direct300.Schedule

namespace Direct300.S0679

def slice : Slice := ⟨2631594756, 2635275979, 7896217879, 7907849848, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230077 := by decide +kernel

def plan : Schedule 2631594756 2635275979 7896217879 7907849848 :=
  .leaf slice bounds.1

end Direct300.S0679
