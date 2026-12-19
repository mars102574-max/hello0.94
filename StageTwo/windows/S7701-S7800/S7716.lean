import Direct300.Schedule

namespace Direct300.S7716

def slice : Slice := ⟨26663463149, 26666763340, 89831887950, 89843531901, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206262 := by decide +kernel

def plan : Schedule 26663463149 26666763340 89831887950 89843531901 :=
  .leaf slice bounds.1

end Direct300.S7716
