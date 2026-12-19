import Direct300.Schedule

namespace Direct300.S0762

def slice : Slice := ⟨2936290975, 2939952010, 8861671358, 8873303327, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228815 := by decide +kernel

def plan : Schedule 2936290975 2939952010 8861671358 8873303327 :=
  .leaf slice bounds.1

end Direct300.S0762
