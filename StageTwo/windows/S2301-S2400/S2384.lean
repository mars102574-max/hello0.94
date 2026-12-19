import Direct300.Schedule

namespace Direct300.S2384

def slice : Slice := ⟨8695174472, 8698650646, 27744243453, 27755888462, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217261 := by decide +kernel

def plan : Schedule 8695174472 8698650646 27744243453 27755888462 :=
  .leaf slice bounds.1

end Direct300.S2384
