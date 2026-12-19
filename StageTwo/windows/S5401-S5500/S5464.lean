import Direct300.Schedule

namespace Direct300.S5464

def slice : Slice := ⟨19178840320, 19182190297, 63609713886, 63621357837, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209374 := by decide +kernel

def plan : Schedule 19178840320 19182190297 63609713886 63621357837 :=
  .leaf slice bounds.1

end Direct300.S5464
