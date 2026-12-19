import Direct300.Schedule

namespace Direct300.S0354

def slice : Slice := ⟨1417753582, 1421562292, 4114469513, 4126129779, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 238045 := by decide +kernel

def plan : Schedule 1417753582 1421562292 4114469513 4126129779 :=
  .leaf slice bounds.1

end Direct300.S0354
