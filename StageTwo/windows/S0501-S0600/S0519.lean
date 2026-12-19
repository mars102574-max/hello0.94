import Direct300.Schedule

namespace Direct300.S0519

def slice : Slice := ⟨2038931434, 2042660544, 6035102740, 6046734710, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233070 := by decide +kernel

def plan : Schedule 2038931434 2042660544 6035102740 6046734710 :=
  .leaf slice bounds.1

end Direct300.S0519
