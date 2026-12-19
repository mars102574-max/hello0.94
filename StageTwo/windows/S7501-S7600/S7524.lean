import Direct300.Schedule

namespace Direct300.S7524

def slice : Slice := ⟨26029481994, 26032785771, 87596249662, 87607893611, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206487 := by decide +kernel

def plan : Schedule 26029481994 26032785771 87596249662 87607893611 :=
  .leaf slice bounds.1

end Direct300.S7524
