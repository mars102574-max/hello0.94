import Direct300.Schedule

namespace Direct300.S6208

def slice : Slice := ⟨21664158781, 21667490171, 72272812247, 72284456193, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208212 := by decide +kernel

def plan : Schedule 21664158781 21667490171 72272812247 72284456193 :=
  .leaf slice bounds.1

end Direct300.S6208
