import Direct300.Schedule

namespace Direct300.S7098

def slice : Slice := ⟨24620314485, 24623626586, 82635927217, 82647571166, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207007 := by decide +kernel

def plan : Schedule 24620314485 24623626586 82635927217 82647571166 :=
  .leaf slice bounds.1

end Direct300.S7098
