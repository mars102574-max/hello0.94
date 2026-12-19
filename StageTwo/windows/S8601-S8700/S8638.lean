import Direct300.Schedule

namespace Direct300.S8638

def slice : Slice := ⟨29698734604, 29702018824, 100567609301, 100579253250, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205264 := by decide +kernel

def plan : Schedule 29698734604 29702018824 100567609301 100579253250 :=
  .leaf slice bounds.1

end Direct300.S8638
