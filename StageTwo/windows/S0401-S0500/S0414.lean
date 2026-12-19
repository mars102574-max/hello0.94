import Direct300.Schedule

namespace Direct300.S0414

def slice : Slice := ⟨1645279120, 1649049453, 4813745931, 4825377899, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235646 := by decide +kernel

def plan : Schedule 1645279120 1649049453 4813745931 4825377899 :=
  .leaf slice bounds.1

end Direct300.S0414
