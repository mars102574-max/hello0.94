import Direct300.Schedule

namespace Direct300.S5310

def slice : Slice := ⟨18662620839, 18665975006, 61816545679, 61828189630, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209636 := by decide +kernel

def plan : Schedule 18662620839 18665975006 61816545679 61828189630 :=
  .leaf slice bounds.1

end Direct300.S5310
