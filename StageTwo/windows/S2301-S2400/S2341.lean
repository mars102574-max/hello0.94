import Direct300.Schedule

namespace Direct300.S2341

def slice : Slice := ⟨8545636123, 8549115164, 27243508048, 27255153058, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217441 := by decide +kernel

def plan : Schedule 8545636123 8549115164 27243508048 27255153058 :=
  .leaf slice bounds.1

end Direct300.S2341
