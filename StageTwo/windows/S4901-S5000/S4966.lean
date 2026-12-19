import Direct300.Schedule

namespace Direct300.S4966

def slice : Slice := ⟨17507107712, 17510471736, 57811027081, 57822671033, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210252 := by decide +kernel

def plan : Schedule 17507107712 17510471736 57811027081 57822671033 :=
  .leaf slice bounds.1

end Direct300.S4966
