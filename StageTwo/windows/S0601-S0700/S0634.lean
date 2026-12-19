import Direct300.Schedule

namespace Direct300.S0634

def slice : Slice := ⟨2465664660, 2469357990, 7372779246, 7384411217, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230834 := by decide +kernel

def plan : Schedule 2465664660 2469357990 7372779246 7384411217 :=
  .leaf slice bounds.1

end Direct300.S0634
