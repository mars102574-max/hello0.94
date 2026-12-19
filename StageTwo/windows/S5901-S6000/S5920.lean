import Direct300.Schedule

namespace Direct300.S5920

def slice : Slice := ⟨20703730784, 20707069067, 68919354817, 68930998766, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208643 := by decide +kernel

def plan : Schedule 20703730784 20707069067 68919354817 68930998766 :=
  .leaf slice bounds.1

end Direct300.S5920
