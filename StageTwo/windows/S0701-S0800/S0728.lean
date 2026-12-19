import Direct300.Schedule

namespace Direct300.S0728

def slice : Slice := ⟨2811677531, 2815346530, 8466184392, 8477816359, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 229313 := by decide +kernel

def plan : Schedule 2811677531 2815346530 8466184392 8477816359 :=
  .leaf slice bounds.1

end Direct300.S0728
