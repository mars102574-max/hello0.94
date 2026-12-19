import Direct300.Schedule

namespace Direct300.S7435

def slice : Slice := ⟨25735369677, 25738675151, 86559938164, 86571582117, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206593 := by decide +kernel

def plan : Schedule 25735369677 25738675151 86559938164 86571582117 :=
  .leaf slice bounds.1

end Direct300.S7435
