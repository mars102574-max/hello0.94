import Direct300.Schedule

namespace Direct300.S4967

def slice : Slice := ⟨17510471736, 17513835730, 57822671033, 57834314983, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210250 := by decide +kernel

def plan : Schedule 17510471736 17513835730 57822671033 57834314983 :=
  .leaf slice bounds.1

end Direct300.S4967
