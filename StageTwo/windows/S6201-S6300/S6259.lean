import Direct300.Schedule

namespace Direct300.S6259

def slice : Slice := ⟨21834030065, 21837360271, 72866653666, 72878297613, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208138 := by decide +kernel

def plan : Schedule 21834030065 21837360271 72866653666 72878297613 :=
  .leaf slice bounds.1

end Direct300.S6259
