import Direct300.Schedule

namespace Direct300.S8576

def slice : Slice := ⟨29495081026, 29498366261, 99845684439, 99857328389, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205328 := by decide +kernel

def plan : Schedule 29495081026 29498366261 99845684439 99857328389 :=
  .leaf slice bounds.1

end Direct300.S8576
