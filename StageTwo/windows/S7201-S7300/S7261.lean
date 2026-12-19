import Direct300.Schedule

namespace Direct300.S7261

def slice : Slice := ⟨25159922823, 25163231676, 84533890970, 84545534918, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206804 := by decide +kernel

def plan : Schedule 25159922823 25163231676 84533890970 84545534918 :=
  .leaf slice bounds.1

end Direct300.S7261
