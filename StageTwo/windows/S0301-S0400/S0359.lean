import Direct300.Schedule

namespace Direct300.S0359

def slice : Slice := ⟨1436791848, 1440597923, 4172770846, 4184431112, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237880 := by decide +kernel

def plan : Schedule 1436791848 1440597923 4172770846 4184431112 :=
  .leaf slice bounds.1

end Direct300.S0359
