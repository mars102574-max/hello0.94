import Direct300.Schedule

namespace Direct300.S4820

def slice : Slice := ⟨17015637904, 17019006337, 56111010471, 56122654419, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210528 := by decide +kernel

def plan : Schedule 17015637904 17019006337 56111010471 56122654419 :=
  .leaf slice bounds.1

end Direct300.S4820
