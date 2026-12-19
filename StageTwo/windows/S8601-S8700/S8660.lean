import Direct300.Schedule

namespace Direct300.S8660

def slice : Slice := ⟨29770983687, 29774267549, 100823776187, 100835420137, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205242 := by decide +kernel

def plan : Schedule 29770983687 29774267549 100823776187 100835420137 :=
  .leaf slice bounds.1

end Direct300.S8660
