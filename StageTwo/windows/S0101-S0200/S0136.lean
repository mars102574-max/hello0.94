import Direct300.Schedule

namespace Direct300.S0136

def slice : Slice := ⟨570574432, 574567813, 1573213123, 1584861636, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 249587 := by decide +kernel

def plan : Schedule 570574432 574567813 1573213123 1584861636 :=
  .leaf slice bounds.1

end Direct300.S0136
