import Direct300.Schedule

namespace Direct300.S0521

def slice : Slice := ⟨2046389307, 2050117723, 6058366679, 6069998647, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 233026 := by decide +kernel

def plan : Schedule 2046389307 2050117723 6058366679 6069998647 :=
  .leaf slice bounds.1

end Direct300.S0521
