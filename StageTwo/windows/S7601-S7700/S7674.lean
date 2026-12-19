import Direct300.Schedule

namespace Direct300.S7674

def slice : Slice := ⟨26524838457, 26528139424, 89342842074, 89354486023, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206311 := by decide +kernel

def plan : Schedule 26524838457 26528139424 89342842074 89354486023 :=
  .leaf slice bounds.1

end Direct300.S7674
