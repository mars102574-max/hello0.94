import Direct300.Schedule

namespace Direct300.S5195

def slice : Slice := ⟨18276705856, 18280063239, 60477491499, 60489135448, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209837 := by decide +kernel

def plan : Schedule 18276705856 18280063239 60477491499 60489135448 :=
  .leaf slice bounds.1

end Direct300.S5195
