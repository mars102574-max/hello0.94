import Direct300.Schedule

namespace Direct300.S0290

def slice : Slice := ⟨1172809547, 1176656127, 3368212473, 3379872739, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 240412 := by decide +kernel

def plan : Schedule 1172809547 1176656127 3368212473 3379872739 :=
  .leaf slice bounds.1

end Direct300.S0290
