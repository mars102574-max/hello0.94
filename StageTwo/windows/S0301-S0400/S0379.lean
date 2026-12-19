import Direct300.Schedule

namespace Direct300.S0379

def slice : Slice := ⟨1512815883, 1516611804, 4405976171, 4417636437, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237246 := by decide +kernel

def plan : Schedule 1512815883 1516611804 4405976171 4417636437 :=
  .leaf slice bounds.1

end Direct300.S0379
