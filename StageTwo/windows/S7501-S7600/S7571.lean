import Direct300.Schedule

namespace Direct300.S7571

def slice : Slice := ⟨26184739092, 26188041982, 88143515286, 88155159235, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206431 := by decide +kernel

def plan : Schedule 26184739092 26188041982 88143515286 88155159235 :=
  .leaf slice bounds.1

end Direct300.S7571
