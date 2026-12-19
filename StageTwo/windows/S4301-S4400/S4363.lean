import Direct300.Schedule

namespace Direct300.S4363

def slice : Slice := ⟨15472932606, 15476316150, 50789717111, 50801362121, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211472 := by decide +kernel

def plan : Schedule 15472932606 15476316150 50789717111 50801362121 :=
  .leaf slice bounds.1

end Direct300.S4363
