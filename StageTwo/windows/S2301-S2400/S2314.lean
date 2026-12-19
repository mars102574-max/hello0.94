import Direct300.Schedule

namespace Direct300.S2314

def slice : Slice := ⟨8451676461, 8455157331, 26929092793, 26940737802, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217555 := by decide +kernel

def plan : Schedule 8451676461 8455157331 26929092793 26940737802 :=
  .leaf slice bounds.1

end Direct300.S2314
