import Direct300.Schedule

namespace Direct300.S2258

def slice : Slice := ⟨8256637919, 8260122659, 26276972263, 26288617272, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217797 := by decide +kernel

def plan : Schedule 8256637919 8260122659 26276972263 26288617272 :=
  .leaf slice bounds.1

end Direct300.S2258
