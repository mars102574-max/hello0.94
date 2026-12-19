import Direct300.Schedule

namespace Direct300.S4541

def slice : Slice := ⟨16074620001, 16077997280, 52862348584, 52873992535, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211080 := by decide +kernel

def plan : Schedule 16074620001 16077997280 52862348584 52873992535 :=
  .leaf slice bounds.1

end Direct300.S4541
