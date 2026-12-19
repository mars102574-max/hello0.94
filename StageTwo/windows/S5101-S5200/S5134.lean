import Direct300.Schedule

namespace Direct300.S5134

def slice : Slice := ⟨18071851757, 18075210877, 59767210583, 59778854532, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209945 := by decide +kernel

def plan : Schedule 18071851757 18075210877 59767210583 59778854532 :=
  .leaf slice bounds.1

end Direct300.S5134
