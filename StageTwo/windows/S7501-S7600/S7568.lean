import Direct300.Schedule

namespace Direct300.S7568

def slice : Slice := ⟨26174830309, 26178133255, 88108583438, 88120227386, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206435 := by decide +kernel

def plan : Schedule 26174830309 26178133255 88108583438 88120227386 :=
  .leaf slice bounds.1

end Direct300.S7568
