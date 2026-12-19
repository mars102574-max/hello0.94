import Direct300.Schedule

namespace Direct300.S0453

def slice : Slice := ⟨1792002903, 1795756713, 5267392746, 5279024714, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234614 := by decide +kernel

def plan : Schedule 1792002903 1795756713 5267392746 5279024714 :=
  .leaf slice bounds.1

end Direct300.S0453
