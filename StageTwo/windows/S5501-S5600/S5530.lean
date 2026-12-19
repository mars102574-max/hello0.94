import Direct300.Schedule

namespace Direct300.S5530

def slice : Slice := ⟨19399881565, 19403229785, 64378214549, 64389858497, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209264 := by decide +kernel

def plan : Schedule 19399881565 19403229785 64378214549 64389858497 :=
  .leaf slice bounds.1

end Direct300.S5530
