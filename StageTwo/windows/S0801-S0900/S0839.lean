import Direct300.Schedule

namespace Direct300.S0839

def slice : Slice := ⟨3217545257, 3221189604, 9757333017, 9768964988, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227772 := by decide +kernel

def plan : Schedule 3217545257 3221189604 9757333017 9768964988 :=
  .leaf slice bounds.1

end Direct300.S0839
