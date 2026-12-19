import Direct300.Schedule

namespace Direct300.S0764

def slice : Slice := ⟨2943612816, 2947273395, 8884935296, 8896567268, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 228787 := by decide +kernel

def plan : Schedule 2943612816 2947273395 8884935296 8896567268 :=
  .leaf slice bounds.1

end Direct300.S0764
