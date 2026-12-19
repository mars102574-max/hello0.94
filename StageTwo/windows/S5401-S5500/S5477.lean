import Direct300.Schedule

namespace Direct300.S5477

def slice : Slice := ⟨19222387930, 19225737559, 63761085231, 63772729181, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209352 := by decide +kernel

def plan : Schedule 19222387930 19225737559 63761085231 63772729181 :=
  .leaf slice bounds.1

end Direct300.S5477
