import Direct300.Schedule

namespace Direct300.S7563

def slice : Slice := ⟨26158315294, 26161618334, 88050363692, 88062007638, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206440 := by decide +kernel

def plan : Schedule 26158315294 26161618334 88050363692 88062007638 :=
  .leaf slice bounds.1

end Direct300.S7563
