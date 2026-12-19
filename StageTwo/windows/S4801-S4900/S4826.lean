import Direct300.Schedule

namespace Direct300.S4826

def slice : Slice := ⟨17035848043, 17039216292, 56180874166, 56192518115, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210516 := by decide +kernel

def plan : Schedule 17035848043 17039216292 56180874166 56192518115 :=
  .leaf slice bounds.1

end Direct300.S4826
