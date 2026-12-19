import Direct300.Schedule

namespace Direct300.S7759

def slice : Slice := ⟨26805354757, 26808654158, 90332577775, 90344221724, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206213 := by decide +kernel

def plan : Schedule 26805354757 26808654158 90332577775 90344221724 :=
  .leaf slice bounds.1

end Direct300.S7759
