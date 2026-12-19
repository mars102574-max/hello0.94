import Direct300.Schedule

namespace Direct300.S7545

def slice : Slice := ⟨26098857340, 26102160720, 87840772602, 87852416552, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206462 := by decide +kernel

def plan : Schedule 26098857340 26102160720 87840772602 87852416552 :=
  .leaf slice bounds.1

end Direct300.S7545
