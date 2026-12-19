import Direct300.Schedule

namespace Direct300.S5529

def slice : Slice := ⟨19396533318, 19399881565, 64366570598, 64378214549, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209266 := by decide +kernel

def plan : Schedule 19396533318 19399881565 64366570598 64378214549 :=
  .leaf slice bounds.1

end Direct300.S5529
