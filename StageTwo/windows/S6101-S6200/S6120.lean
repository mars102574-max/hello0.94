import Direct300.Schedule

namespace Direct300.S6120

def slice : Slice := ⟨21370904565, 21374238025, 71248144697, 71259788648, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208342 := by decide +kernel

def plan : Schedule 21370904565 21374238025 71248144697 71259788648 :=
  .leaf slice bounds.1

end Direct300.S6120
