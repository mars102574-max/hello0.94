import Direct300.Schedule

namespace Direct300.S4660

def slice : Slice := ⟨16476288343, 16479661778, 54247978566, 54259622513, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210840 := by decide +kernel

def plan : Schedule 16476288343 16479661778 54247978566 54259622513 :=
  .leaf slice bounds.1

end Direct300.S4660
