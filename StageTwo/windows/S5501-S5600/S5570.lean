import Direct300.Schedule

namespace Direct300.S5570

def slice : Slice := ⟨19533789792, 19537136959, 64843972523, 64855616474, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209198 := by decide +kernel

def plan : Schedule 19533789792 19537136959 64843972523 64855616474 :=
  .leaf slice bounds.1

end Direct300.S5570
