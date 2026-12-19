import Direct300.Schedule

namespace Direct300.S2456

def slice : Slice := ⟨8945292087, 8948763585, 28582684131, 28594329141, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216969 := by decide +kernel

def plan : Schedule 8945292087 8948763585 28582684131 28594329141 :=
  .leaf slice bounds.1

end Direct300.S2456
