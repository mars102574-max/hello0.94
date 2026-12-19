import Direct300.Schedule

namespace Direct300.S6731

def slice : Slice := ⟨23403385162, 23406704881, 78362597783, 78374241734, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207483 := by decide +kernel

def plan : Schedule 23403385162 23406704881 78362597783 78374241734 :=
  .leaf slice bounds.1

end Direct300.S6731
