import Direct300.Schedule

namespace Direct300.S7538

def slice : Slice := ⟨26075733151, 26079036663, 87759264955, 87770908904, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206470 := by decide +kernel

def plan : Schedule 26075733151 26079036663 87759264955 87770908904 :=
  .leaf slice bounds.1

end Direct300.S7538
