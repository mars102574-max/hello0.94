import Direct300.Schedule

namespace Direct300.S7564

def slice : Slice := ⟨26161618334, 26164921356, 88062007638, 88073651588, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206439 := by decide +kernel

def plan : Schedule 26161618334 26164921356 88062007638 88073651588 :=
  .leaf slice bounds.1

end Direct300.S7564
