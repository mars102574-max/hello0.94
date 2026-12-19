import Direct300.Schedule

namespace Direct300.S6121

def slice : Slice := ⟨21374238025, 21377571460, 71259788648, 71271432594, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208340 := by decide +kernel

def plan : Schedule 21374238025 21377571460 71259788648 71271432594 :=
  .leaf slice bounds.1

end Direct300.S6121
