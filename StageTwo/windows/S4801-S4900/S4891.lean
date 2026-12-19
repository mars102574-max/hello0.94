import Direct300.Schedule

namespace Direct300.S4891

def slice : Slice := ⟨17254720780, 17258087051, 56937730879, 56949374828, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210392 := by decide +kernel

def plan : Schedule 17254720780 17258087051 56937730879 56949374828 :=
  .leaf slice bounds.1

end Direct300.S4891
