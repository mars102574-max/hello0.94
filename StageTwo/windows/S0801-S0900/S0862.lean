import Direct300.Schedule

namespace Direct300.S0862

def slice : Slice := ⟨3301313689, 3304953374, 10024868319, 10036500289, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227481 := by decide +kernel

def plan : Schedule 3301313689 3304953374 10024868319 10036500289 :=
  .leaf slice bounds.1

end Direct300.S0862
