import Direct300.Schedule

namespace Direct300.S6851

def slice : Slice := ⟨23801599833, 23804917012, 79759871714, 79771515662, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207324 := by decide +kernel

def plan : Schedule 23801599833 23804917012 79759871714 79771515662 :=
  .leaf slice bounds.1

end Direct300.S6851
