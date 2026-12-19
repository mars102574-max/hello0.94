import Direct300.Schedule

namespace Direct300.S0358

def slice : Slice := ⟨1432985249, 1436791848, 4161110579, 4172770846, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 237913 := by decide +kernel

def plan : Schedule 1432985249 1436791848 4161110579 4172770846 :=
  .leaf slice bounds.1

end Direct300.S0358
