import Direct300.Schedule

namespace Direct300.S0675

def slice : Slice := ⟨2616867265, 2620549528, 7849690001, 7861321971, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230142 := by decide +kernel

def plan : Schedule 2616867265 2620549528 7849690001 7861321971 :=
  .leaf slice bounds.1

end Direct300.S0675
