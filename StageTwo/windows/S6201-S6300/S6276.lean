import Direct300.Schedule

namespace Direct300.S6276

def slice : Slice := ⟨21890640436, 21893970250, 73064600805, 73076244754, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208114 := by decide +kernel

def plan : Schedule 21890640436 21893970250 73064600805 73076244754 :=
  .leaf slice bounds.1

end Direct300.S6276
