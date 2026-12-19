import Direct300.Schedule

namespace Direct300.S0292

def slice : Slice := ⟨1180502047, 1184347309, 3391533006, 3403193270, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 240329 := by decide +kernel

def plan : Schedule 1180502047 1184347309 3391533006 3403193270 :=
  .leaf slice bounds.1

end Direct300.S0292
