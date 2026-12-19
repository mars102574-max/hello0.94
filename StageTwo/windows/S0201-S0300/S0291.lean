import Direct300.Schedule

namespace Direct300.S0291

def slice : Slice := ⟨1176656127, 1180502047, 3379872739, 3391533006, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 240370 := by decide +kernel

def plan : Schedule 1176656127 1180502047 3379872739 3391533006 :=
  .leaf slice bounds.1

end Direct300.S0291
