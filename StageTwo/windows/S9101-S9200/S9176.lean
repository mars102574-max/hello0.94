import Direct300.Schedule

namespace Direct300.S9176

def slice : Slice := ⟨31463341438, 31466617172, 106832054080, 106843698032, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204734 := by decide +kernel

def plan : Schedule 31463341438 31466617172 106832054080 106843698032 :=
  .leaf slice bounds.1

end Direct300.S9176
