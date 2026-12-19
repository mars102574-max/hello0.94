import Direct300.Schedule

namespace Direct300.S6180

def slice : Slice := ⟨21570870349, 21574202395, 71946781661, 71958425612, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208253 := by decide +kernel

def plan : Schedule 21570870349 21574202395 71946781661 71958425612 :=
  .leaf slice bounds.1

end Direct300.S6180
