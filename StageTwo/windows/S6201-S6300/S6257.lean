import Direct300.Schedule

namespace Direct300.S6257

def slice : Slice := ⟨21827369582, 21830699835, 72843365766, 72855009716, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208141 := by decide +kernel

def plan : Schedule 21827369582 21830699835 72843365766 72855009716 :=
  .leaf slice bounds.1

end Direct300.S6257
