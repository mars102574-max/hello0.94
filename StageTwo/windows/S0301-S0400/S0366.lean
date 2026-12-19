import Direct300.Schedule

namespace Direct300.S0366

def slice : Slice := ⟨1463423460, 1467225912, 4254392708, 4266052974, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237654 := by decide +kernel

def plan : Schedule 1463423460 1467225912 4254392708 4266052974 :=
  .leaf slice bounds.1

end Direct300.S0366
