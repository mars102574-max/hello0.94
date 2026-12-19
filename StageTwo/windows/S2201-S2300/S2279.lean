import Direct300.Schedule

namespace Direct300.S2279

def slice : Slice := ⟨8329802801, 8333286078, 26521517462, 26533162473, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217705 := by decide +kernel

def plan : Schedule 8329802801 8333286078 26521517462 26533162473 :=
  .leaf slice bounds.1

end Direct300.S2279
