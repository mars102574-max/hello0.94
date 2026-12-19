import Direct300.Schedule

namespace Direct300.S0861

def slice : Slice := ⟨3297673804, 3301313689, 10013236348, 10024868319, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227493 := by decide +kernel

def plan : Schedule 3297673804 3301313689 10013236348 10024868319 :=
  .leaf slice bounds.1

end Direct300.S0861
