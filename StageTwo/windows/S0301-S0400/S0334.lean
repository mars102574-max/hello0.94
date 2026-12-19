import Direct300.Schedule

namespace Direct300.S0334

def slice : Slice := ⟨1341465376, 1345285054, 3881264186, 3892924453, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 238730 := by decide +kernel

def plan : Schedule 1341465376 1345285054 3881264186 3892924453 :=
  .leaf slice bounds.1

end Direct300.S0334
