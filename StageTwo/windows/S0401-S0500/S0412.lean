import Direct300.Schedule

namespace Direct300.S0412

def slice : Slice := ⟨1637737114, 1641508340, 4790481992, 4802113960, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235702 := by decide +kernel

def plan : Schedule 1637737114 1641508340 4790481992 4802113960 :=
  .leaf slice bounds.1

end Direct300.S0412
