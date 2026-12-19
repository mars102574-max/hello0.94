import Direct300.Schedule

namespace Direct300.S2260

def slice : Slice := ⟨8263607329, 8267091929, 26300262282, 26311907292, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217788 := by decide +kernel

def plan : Schedule 8263607329 8267091929 26300262282 26311907292 :=
  .leaf slice bounds.1

end Direct300.S2260
