import Direct300.Schedule

namespace Direct300.S5949

def slice : Slice := ⟨20800531044, 20803868617, 69257029350, 69268673299, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208599 := by decide +kernel

def plan : Schedule 20800531044 20803868617 69257029350 69268673299 :=
  .leaf slice bounds.1

end Direct300.S5949
