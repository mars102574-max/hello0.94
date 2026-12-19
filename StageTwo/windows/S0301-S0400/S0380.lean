import Direct300.Schedule

namespace Direct300.S0380

def slice : Slice := ⟨1516611804, 1520407233, 4417636437, 4429296703, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237215 := by decide +kernel

def plan : Schedule 1516611804 1520407233 4417636437 4429296703 :=
  .leaf slice bounds.1

end Direct300.S0380
