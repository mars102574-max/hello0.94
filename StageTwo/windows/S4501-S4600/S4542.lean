import Direct300.Schedule

namespace Direct300.S4542

def slice : Slice := ⟨16077997280, 16081374526, 52873992535, 52885636486, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211078 := by decide +kernel

def plan : Schedule 16077997280 16081374526 52873992535 52885636486 :=
  .leaf slice bounds.1

end Direct300.S4542
