import Direct300.Schedule

namespace Direct300.S0520

def slice : Slice := ⟨2042660544, 2046389307, 6046734710, 6058366679, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233048 := by decide +kernel

def plan : Schedule 2042660544 2046389307 6046734710 6058366679 :=
  .leaf slice bounds.1

end Direct300.S0520
