import Direct300.Schedule

namespace Direct300.S4504

def slice : Slice := ⟨15949637601, 15953016097, 52431522456, 52443166406, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211156 := by decide +kernel

def plan : Schedule 15949637601 15953016097 52431522456 52443166406 :=
  .leaf slice bounds.1

end Direct300.S4504
