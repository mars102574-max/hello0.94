import Direct300.Schedule

namespace Direct300.S0378

def slice : Slice := ⟨1509019468, 1512815883, 4394315905, 4405976171, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237276 := by decide +kernel

def plan : Schedule 1509019468 1512815883 4394315905 4405976171 :=
  .leaf slice bounds.1

end Direct300.S0378
