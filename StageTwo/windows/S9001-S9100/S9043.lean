import Direct300.Schedule

namespace Direct300.S9043

def slice : Slice := ⟨31027532126, 31030809906, 105283408810, 105295052759, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204862 := by decide +kernel

def plan : Schedule 31027532126 31030809906 105283408810 105295052759 :=
  .leaf slice bounds.1

end Direct300.S9043
