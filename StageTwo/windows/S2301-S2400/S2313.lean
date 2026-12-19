import Direct300.Schedule

namespace Direct300.S2313

def slice : Slice := ⟨8448195522, 8451676461, 26917447783, 26929092793, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217559 := by decide +kernel

def plan : Schedule 8448195522 8451676461 26917447783 26929092793 :=
  .leaf slice bounds.1

end Direct300.S2313
