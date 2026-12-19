import Direct300.Schedule

namespace Direct300.S9170

def slice : Slice := ⟨31443686718, 31446962543, 106762190385, 106773834335, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204740 := by decide +kernel

def plan : Schedule 31443686718 31446962543 106762190385 106773834335 :=
  .leaf slice bounds.1

end Direct300.S9170
