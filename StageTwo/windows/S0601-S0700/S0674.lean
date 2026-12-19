import Direct300.Schedule

namespace Direct300.S0674

def slice : Slice := ⟨2613184740, 2616867265, 7838058030, 7849690001, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230158 := by decide +kernel

def plan : Schedule 2613184740 2616867265 7838058030 7849690001 :=
  .leaf slice bounds.1

end Direct300.S0674
