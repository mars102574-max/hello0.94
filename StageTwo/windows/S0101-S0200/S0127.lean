import Direct300.Schedule

namespace Direct300.S0127

def slice : Slice := ⟨534563790, 538571372, 1468376501, 1480025015, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 250474 := by decide +kernel

def plan : Schedule 534563790 538571372 1468376501 1480025015 :=
  .leaf slice bounds.1

end Direct300.S0127
