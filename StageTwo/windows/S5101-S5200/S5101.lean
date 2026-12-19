import Direct300.Schedule

namespace Direct300.S5101

def slice : Slice := ⟨17960984670, 17964344740, 59382960251, 59394604202, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210005 := by decide +kernel

def plan : Schedule 17960984670 17964344740 59382960251 59394604202 :=
  .leaf slice bounds.1

end Direct300.S5101
