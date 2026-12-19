import Direct300.Schedule

namespace Direct300.S7575

def slice : Slice := ⟨26197950539, 26201253354, 88190091081, 88201735031, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206426 := by decide +kernel

def plan : Schedule 26197950539 26201253354 88190091081 88201735031 :=
  .leaf slice bounds.1

end Direct300.S7575
