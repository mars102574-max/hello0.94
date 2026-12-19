import Direct300.Schedule

namespace Direct300.S7715

def slice : Slice := ⟨26660162939, 26663463149, 89820243999, 89831887950, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206264 := by decide +kernel

def plan : Schedule 26660162939 26663463149 89820243999 89831887950 :=
  .leaf slice bounds.1

end Direct300.S7715
