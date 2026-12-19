import Direct300.Schedule

namespace Direct300.S7539

def slice : Slice := ⟨26079036663, 26082340156, 87770908904, 87782552853, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206469 := by decide +kernel

def plan : Schedule 26079036663 26082340156 87770908904 87782552853 :=
  .leaf slice bounds.1

end Direct300.S7539
