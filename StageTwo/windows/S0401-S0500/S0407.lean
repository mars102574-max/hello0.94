import Direct300.Schedule

namespace Direct300.S0407

def slice : Slice := ⟨1618874235, 1622647714, 4732322143, 4743954111, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235843 := by decide +kernel

def plan : Schedule 1618874235 1622647714 4732322143 4743954111 :=
  .leaf slice bounds.1

end Direct300.S0407
