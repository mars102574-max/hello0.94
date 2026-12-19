import Direct300.Schedule

namespace Direct300.S4322

def slice : Slice := ⟨15334177745, 15337562699, 50312271725, 50323916735, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211560 := by decide +kernel

def plan : Schedule 15334177745 15337562699 50312271725 50323916735 :=
  .leaf slice bounds.1

end Direct300.S4322
