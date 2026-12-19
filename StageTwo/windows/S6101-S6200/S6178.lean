import Direct300.Schedule

namespace Direct300.S6178

def slice : Slice := ⟨21564206188, 21567538280, 71923493764, 71935137712, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208256 := by decide +kernel

def plan : Schedule 21564206188 21567538280 71923493764 71935137712 :=
  .leaf slice bounds.1

end Direct300.S6178
