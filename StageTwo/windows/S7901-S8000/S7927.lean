import Direct300.Schedule

namespace Direct300.S7927

def slice : Slice := ⟨27359399221, 27362695581, 92288761275, 92300405224, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206023 := by decide +kernel

def plan : Schedule 27359399221 27362695581 92288761275 92300405224 :=
  .leaf slice bounds.1

end Direct300.S7927
