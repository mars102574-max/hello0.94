import Direct300.Schedule

namespace Direct300.S0341

def slice : Slice := ⟨1368191315, 1372007074, 3962886052, 3974546317, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 238485 := by decide +kernel

def plan : Schedule 1368191315 1372007074 3962886052 3974546317 :=
  .leaf slice bounds.1

end Direct300.S0341
