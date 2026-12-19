import Direct300.Schedule

namespace Direct300.S8670

def slice : Slice := ⟨29803821577, 29807105276, 100940215683, 100951859631, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205232 := by decide +kernel

def plan : Schedule 29803821577 29807105276 100940215683 100951859631 :=
  .leaf slice bounds.1

end Direct300.S8670
