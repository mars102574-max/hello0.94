import Direct300.Schedule

namespace Direct300.S2455

def slice : Slice := ⟨8941820525, 8945292087, 28571039121, 28582684131, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216973 := by decide +kernel

def plan : Schedule 8941820525 8945292087 28571039121 28582684131 :=
  .leaf slice bounds.1

end Direct300.S2455
