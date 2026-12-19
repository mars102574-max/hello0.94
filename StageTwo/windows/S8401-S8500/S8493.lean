import Direct300.Schedule

namespace Direct300.S8493

def slice : Slice := ⟨29222349045, 29225635651, 98879236636, 98890880586, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205413 := by decide +kernel

def plan : Schedule 29222349045 29225635651 98879236636 98890880586 :=
  .leaf slice bounds.1

end Direct300.S8493
