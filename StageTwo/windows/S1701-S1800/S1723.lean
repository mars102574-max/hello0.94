import Direct300.Schedule

namespace Direct300.S1723

def slice : Slice := ⟨6381270373, 6384798395, 20046892221, 20058537231, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220502 := by decide +kernel

def plan : Schedule 6381270373 6384798395 20046892221 20058537231 :=
  .leaf slice bounds.1

end Direct300.S1723
