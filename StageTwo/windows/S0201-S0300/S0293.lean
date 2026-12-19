import Direct300.Schedule

namespace Direct300.S0293

def slice : Slice := ⟨1184347309, 1188191916, 3403193270, 3414853535, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 240288 := by decide +kernel

def plan : Schedule 1184347309 1188191916 3403193270 3414853535 :=
  .leaf slice bounds.1

end Direct300.S0293
