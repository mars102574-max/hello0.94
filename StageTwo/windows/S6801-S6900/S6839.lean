import Direct300.Schedule

namespace Direct300.S6839

def slice : Slice := ⟨23761792044, 23765109476, 79620144319, 79631788271, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207340 := by decide +kernel

def plan : Schedule 23761792044 23765109476 79620144319 79631788271 :=
  .leaf slice bounds.1

end Direct300.S6839
