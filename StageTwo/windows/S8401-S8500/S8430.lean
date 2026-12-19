import Direct300.Schedule

namespace Direct300.S8430

def slice : Slice := ⟨29015259310, 29018546966, 98145667826, 98157311775, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205479 := by decide +kernel

def plan : Schedule 29015259310 29018546966 98145667826 98157311775 :=
  .leaf slice bounds.1

end Direct300.S8430
