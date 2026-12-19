import Direct300.Schedule

namespace Direct300.S6790

def slice : Slice := ⟨23599212127, 23602530591, 79049590801, 79061234750, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207404 := by decide +kernel

def plan : Schedule 23599212127 23602530591 79049590801 79061234750 :=
  .leaf slice bounds.1

end Direct300.S6790
