import Direct300.Schedule

namespace Direct300.S9308

def slice : Slice := ⟨31895606893, 31898880626, 108369055404, 108380699353, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204609 := by decide +kernel

def plan : Schedule 31895606893 31898880626 108369055404 108380699353 :=
  .leaf slice bounds.1

end Direct300.S9308
