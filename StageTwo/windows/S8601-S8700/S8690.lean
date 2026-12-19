import Direct300.Schedule

namespace Direct300.S8690

def slice : Slice := ⟨29869492487, 29872775862, 101173094671, 101184738620, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205211 := by decide +kernel

def plan : Schedule 29869492487 29872775862 101173094671 101184738620 :=
  .leaf slice bounds.1

end Direct300.S8690
