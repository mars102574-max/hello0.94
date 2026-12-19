import Direct300.Schedule

namespace Direct300.S6111

def slice : Slice := ⟨21340902364, 21344236036, 71143349155, 71154993101, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208355 := by decide +kernel

def plan : Schedule 21340902364 21344236036 71143349155 71154993101 :=
  .leaf slice bounds.1

end Direct300.S6111
