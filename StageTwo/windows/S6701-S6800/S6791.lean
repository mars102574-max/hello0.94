import Direct300.Schedule

namespace Direct300.S6791

def slice : Slice := ⟨23602530591, 23605849034, 79061234750, 79072878699, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207403 := by decide +kernel

def plan : Schedule 23602530591 23605849034 79061234750 79072878699 :=
  .leaf slice bounds.1

end Direct300.S6791
