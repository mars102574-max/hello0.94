import Direct300.Schedule

namespace Direct300.S0237

def slice : Slice := ⟨967923497, 971809173, 2750218360, 2761878624, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 242855 := by decide +kernel

def plan : Schedule 967923497 971809173 2750218360 2761878624 :=
  .leaf slice bounds.1

end Direct300.S0237
