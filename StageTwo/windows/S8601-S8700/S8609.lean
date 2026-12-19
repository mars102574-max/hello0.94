import Direct300.Schedule

namespace Direct300.S8609

def slice : Slice := ⟨29603485116, 29606769810, 100229934768, 100241578717, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205294 := by decide +kernel

def plan : Schedule 29603485116 29606769810 100229934768 100241578717 :=
  .leaf slice bounds.1

end Direct300.S8609
