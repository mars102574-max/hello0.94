import Direct300.Schedule

namespace Direct300.S6060

def slice : Slice := ⟨21170853491, 21174188380, 70549507732, 70561151683, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208431 := by decide +kernel

def plan : Schedule 21170853491 21174188380 70549507732 70561151683 :=
  .leaf slice bounds.1

end Direct300.S6060
