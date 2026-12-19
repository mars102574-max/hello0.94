import Direct300.Schedule

namespace Direct300.S7444

def slice : Slice := ⟨25765118245, 25768423546, 86664733710, 86676377661, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206582 := by decide +kernel

def plan : Schedule 25765118245 25768423546 86664733710 86676377661 :=
  .leaf slice bounds.1

end Direct300.S7444
