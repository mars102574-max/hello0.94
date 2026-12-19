import Direct300.Schedule

namespace Direct300.S0527

def slice : Slice := ⟨2068754632, 2072480984, 6128158498, 6139790467, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232897 := by decide +kernel

def plan : Schedule 2068754632 2072480984 6128158498 6139790467 :=
  .leaf slice bounds.1

end Direct300.S0527
