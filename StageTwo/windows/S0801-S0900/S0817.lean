import Direct300.Schedule

namespace Direct300.S0817

def slice : Slice := ⟨3137317068, 3140966007, 9501429685, 9513061657, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 228059 := by decide +kernel

def plan : Schedule 3137317068 3140966007 9501429685 9513061657 :=
  .leaf slice bounds.1

end Direct300.S0817
