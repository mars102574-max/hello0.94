import Direct300.Schedule

namespace Direct300.S6046

def slice : Slice := ⟨21124162537, 21127497761, 70386492440, 70398136389, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208452 := by decide +kernel

def plan : Schedule 21124162537 21127497761 70386492440 70398136389 :=
  .leaf slice bounds.1

end Direct300.S6046
