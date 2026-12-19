import Direct300.Schedule

namespace Direct300.S9177

def slice : Slice := ⟨31466617172, 31469892890, 106843698032, 106855341981, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204733 := by decide +kernel

def plan : Schedule 31466617172 31469892890 106843698032 106855341981 :=
  .leaf slice bounds.1

end Direct300.S9177
