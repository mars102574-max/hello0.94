import Direct300.Schedule

namespace Direct300.S6905

def slice : Slice := ⟨23980697610, 23984013662, 80388644982, 80400288930, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207254 := by decide +kernel

def plan : Schedule 23980697610 23984013662 80388644982 80400288930 :=
  .leaf slice bounds.1

end Direct300.S6905
