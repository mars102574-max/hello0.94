import Direct300.Schedule

namespace Direct300.S0207

def slice : Slice := ⟨850949815, 854862157, 2400410369, 2412070636, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 244522 := by decide +kernel

def plan : Schedule 850949815 854862157 2400410369 2412070636 :=
  .leaf slice bounds.1

end Direct300.S0207
