import Direct300.Schedule

namespace Direct300.S2201

def slice : Slice := ⟨8057890892, 8061379679, 25613206728, 25624851736, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218050 := by decide +kernel

def plan : Schedule 8057890892 8061379679 25613206728 25624851736 :=
  .leaf slice bounds.1

end Direct300.S2201
