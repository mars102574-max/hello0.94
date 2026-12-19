import Direct300.Schedule

namespace Direct300.S2259

def slice : Slice := ⟨8260122659, 8263607329, 26288617272, 26300262282, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217792 := by decide +kernel

def plan : Schedule 8260122659 8263607329 26288617272 26300262282 :=
  .leaf slice bounds.1

end Direct300.S2259
