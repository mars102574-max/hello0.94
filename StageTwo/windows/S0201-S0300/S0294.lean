import Direct300.Schedule

namespace Direct300.S0294

def slice : Slice := ⟨1188191916, 1192035871, 3414853535, 3426513803, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 240248 := by decide +kernel

def plan : Schedule 1188191916 1192035871 3414853535 3426513803 :=
  .leaf slice bounds.1

end Direct300.S0294
