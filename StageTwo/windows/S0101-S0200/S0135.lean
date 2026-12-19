import Direct300.Schedule

namespace Direct300.S0135

def slice : Slice := ⟨566579524, 570574432, 1561564608, 1573213123, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 249682 := by decide +kernel

def plan : Schedule 566579524 570574432 1561564608 1573213123 :=
  .leaf slice bounds.1

end Direct300.S0135
