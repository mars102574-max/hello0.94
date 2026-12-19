import Direct300.Schedule

namespace Direct300.S6256

def slice : Slice := ⟨21824039306, 21827369582, 72831721816, 72843365766, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208143 := by decide +kernel

def plan : Schedule 21824039306 21827369582 72831721816 72843365766 :=
  .leaf slice bounds.1

end Direct300.S6256
