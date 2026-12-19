import Direct300.Schedule

namespace Direct300.S4638

def slice : Slice := ⟨16402064689, 16405438827, 53991811677, 54003455626, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210884 := by decide +kernel

def plan : Schedule 16402064689 16405438827 53991811677 54003455626 :=
  .leaf slice bounds.1

end Direct300.S4638
