import Direct300.Schedule

namespace Direct300.S6204

def slice : Slice := ⟨21650832984, 21654164468, 72226236449, 72237880398, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208218 := by decide +kernel

def plan : Schedule 21650832984 21654164468 72226236449 72237880398 :=
  .leaf slice bounds.1

end Direct300.S6204
