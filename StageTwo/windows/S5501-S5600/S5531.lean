import Direct300.Schedule

namespace Direct300.S5531

def slice : Slice := ⟨19403229785, 19406577978, 64389858497, 64401502445, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209263 := by decide +kernel

def plan : Schedule 19403229785 19406577978 64389858497 64401502445 :=
  .leaf slice bounds.1

end Direct300.S5531
