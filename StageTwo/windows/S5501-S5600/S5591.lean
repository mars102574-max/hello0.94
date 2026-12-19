import Direct300.Schedule

namespace Direct300.S5591

def slice : Slice := ⟨19604074784, 19607421401, 65088495462, 65100139413, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209164 := by decide +kernel

def plan : Schedule 19604074784 19607421401 65088495462 65100139413 :=
  .leaf slice bounds.1

end Direct300.S5591
