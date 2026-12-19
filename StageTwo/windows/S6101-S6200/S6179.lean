import Direct300.Schedule

namespace Direct300.S6179

def slice : Slice := ⟨21567538280, 21570870349, 71935137712, 71946781661, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208255 := by decide +kernel

def plan : Schedule 21567538280 21570870349 71935137712 71946781661 :=
  .leaf slice bounds.1

end Direct300.S6179
