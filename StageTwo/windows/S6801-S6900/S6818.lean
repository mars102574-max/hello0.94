import Direct300.Schedule

namespace Direct300.S6818

def slice : Slice := ⟨23692121134, 23695439007, 79375621382, 79387265331, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207368 := by decide +kernel

def plan : Schedule 23692121134 23695439007 79375621382 79387265331 :=
  .leaf slice bounds.1

end Direct300.S6818
