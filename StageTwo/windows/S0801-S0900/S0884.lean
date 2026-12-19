import Direct300.Schedule

namespace Direct300.S0884

def slice : Slice := ⟨3381341034, 3384976385, 10280771649, 10292403619, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227210 := by decide +kernel

def plan : Schedule 3381341034 3384976385 10280771649 10292403619 :=
  .leaf slice bounds.1

end Direct300.S0884
