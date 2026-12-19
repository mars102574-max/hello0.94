import Direct300.Schedule

namespace Direct300.S8532

def slice : Slice := ⟨29350514391, 29353800351, 99333350665, 99344994615, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205373 := by decide +kernel

def plan : Schedule 29350514391 29353800351 99333350665 99344994615 :=
  .leaf slice bounds.1

end Direct300.S8532
