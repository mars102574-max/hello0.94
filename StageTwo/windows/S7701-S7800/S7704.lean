import Direct300.Schedule

namespace Direct300.S7704

def slice : Slice := ⟨26623859419, 26627159831, 89692160556, 89703804505, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206276 := by decide +kernel

def plan : Schedule 26623859419 26627159831 89692160556 89703804505 :=
  .leaf slice bounds.1

end Direct300.S7704
