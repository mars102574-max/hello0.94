import Direct300.Schedule

namespace Direct300.S2202

def slice : Slice := ⟨8061379679, 8064868395, 25624851736, 25636496746, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218045 := by decide +kernel

def plan : Schedule 8061379679 8064868395 25624851736 25636496746 :=
  .leaf slice bounds.1

end Direct300.S2202
