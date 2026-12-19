import Direct300.Schedule

namespace Direct300.S0707

def slice : Slice := ⟨2734572448, 2738246572, 8221913030, 8233544998, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229633 := by decide +kernel

def plan : Schedule 2734572448 2738246572 8221913030 8233544998 :=
  .leaf slice bounds.1

end Direct300.S0707
