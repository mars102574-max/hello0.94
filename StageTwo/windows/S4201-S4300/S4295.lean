import Direct300.Schedule

namespace Direct300.S4295

def slice : Slice := ⟨15242770895, 15246156785, 49997856470, 50009501478, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211619 := by decide +kernel

def plan : Schedule 15242770895 15246156785 49997856470 50009501478 :=
  .leaf slice bounds.1

end Direct300.S4295
