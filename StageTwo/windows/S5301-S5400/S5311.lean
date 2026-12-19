import Direct300.Schedule

namespace Direct300.S5311

def slice : Slice := ⟨18665975006, 18669329145, 61828189630, 61839833578, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209634 := by decide +kernel

def plan : Schedule 18665975006 18669329145 61828189630 61839833578 :=
  .leaf slice bounds.1

end Direct300.S5311
