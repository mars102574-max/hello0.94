import Direct300.Schedule

namespace Direct300.S7546

def slice : Slice := ⟨26102160720, 26105464081, 87852416552, 87864060500, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206461 := by decide +kernel

def plan : Schedule 26102160720 26105464081 87852416552 87864060500 :=
  .leaf slice bounds.1

end Direct300.S7546
