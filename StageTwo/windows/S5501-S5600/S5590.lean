import Direct300.Schedule

namespace Direct300.S5590

def slice : Slice := ⟨19600728141, 19604074784, 65076851511, 65088495462, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209166 := by decide +kernel

def plan : Schedule 19600728141 19604074784 65076851511 65088495462 :=
  .leaf slice bounds.1

end Direct300.S5590
