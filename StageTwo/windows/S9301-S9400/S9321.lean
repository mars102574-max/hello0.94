import Direct300.Schedule

namespace Direct300.S9321

def slice : Slice := ⟨31938164253, 31941437791, 108520426744, 108532070693, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204597 := by decide +kernel

def plan : Schedule 31938164253 31941437791 108520426744 108532070693 :=
  .leaf slice bounds.1

end Direct300.S9321
