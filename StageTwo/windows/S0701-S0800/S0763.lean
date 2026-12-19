import Direct300.Schedule

namespace Direct300.S0763

def slice : Slice := ⟨2939952010, 2943612816, 8873303327, 8884935296, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228801 := by decide +kernel

def plan : Schedule 2939952010 2943612816 8873303327 8884935296 :=
  .leaf slice bounds.1

end Direct300.S0763
