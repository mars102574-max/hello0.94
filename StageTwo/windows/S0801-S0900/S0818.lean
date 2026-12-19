import Direct300.Schedule

namespace Direct300.S0818

def slice : Slice := ⟨3140966007, 3144614733, 9513061657, 9524693624, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 228046 := by decide +kernel

def plan : Schedule 3140966007 3144614733 9513061657 9524693624 :=
  .leaf slice bounds.1

end Direct300.S0818
