import Direct300.Schedule

namespace Direct300.S8558

def slice : Slice := ⟨29435943985, 29439229516, 99636093350, 99647737299, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205346 := by decide +kernel

def plan : Schedule 29435943985 29439229516 99636093350 99647737299 :=
  .leaf slice bounds.1

end Direct300.S8558
