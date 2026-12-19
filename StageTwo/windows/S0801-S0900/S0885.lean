import Direct300.Schedule

namespace Direct300.S0885

def slice : Slice := ⟨3384976385, 3388611542, 10292403619, 10304035589, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227198 := by decide +kernel

def plan : Schedule 3384976385 3388611542 10292403619 10304035589 :=
  .leaf slice bounds.1

end Direct300.S0885
