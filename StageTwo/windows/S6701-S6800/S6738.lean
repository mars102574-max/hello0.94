import Direct300.Schedule

namespace Direct300.S6738

def slice : Slice := ⟨23426622745, 23429942314, 78444105430, 78455749379, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207474 := by decide +kernel

def plan : Schedule 23426622745 23429942314 78444105430 78455749379 :=
  .leaf slice bounds.1

end Direct300.S6738
