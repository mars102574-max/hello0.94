import Direct300.Schedule

namespace Direct300.S6059

def slice : Slice := ⟨21167518579, 21170853491, 70537863785, 70549507732, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208432 := by decide +kernel

def plan : Schedule 21167518579 21170853491 70537863785 70549507732 :=
  .leaf slice bounds.1

end Direct300.S6059
