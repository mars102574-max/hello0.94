import Direct300.Schedule

namespace Direct300.S5541

def slice : Slice := ⟨19436710532, 19440058461, 64506297993, 64517941941, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209246 := by decide +kernel

def plan : Schedule 19436710532 19440058461 64506297993 64517941941 :=
  .leaf slice bounds.1

end Direct300.S5541
