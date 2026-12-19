import Direct300.Schedule

namespace Direct300.S6181

def slice : Slice := ⟨21574202395, 21577534417, 71958425612, 71970069560, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208252 := by decide +kernel

def plan : Schedule 21574202395 21577534417 71958425612 71970069560 :=
  .leaf slice bounds.1

end Direct300.S6181
