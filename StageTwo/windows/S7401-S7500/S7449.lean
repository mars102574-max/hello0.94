import Direct300.Schedule

namespace Direct300.S7449

def slice : Slice := ⟨25781644557, 25784949762, 86722953459, 86734597408, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206576 := by decide +kernel

def plan : Schedule 25781644557 25784949762 86722953459 86734597408 :=
  .leaf slice bounds.1

end Direct300.S7449
