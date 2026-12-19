import Direct300.Schedule

namespace Direct300.S2236

def slice : Slice := ⟨8179955857, 8183442146, 26020782058, 26032427068, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217894 := by decide +kernel

def plan : Schedule 8179955857 8183442146 26020782058 26032427068 :=
  .leaf slice bounds.1

end Direct300.S2236
