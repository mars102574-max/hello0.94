import Direct300.Schedule

namespace Direct300.S2997

def slice : Slice := ⟨10814707212, 10818147736, 34882634233, 34894279243, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215033 := by decide +kernel

def plan : Schedule 10814707212 10818147736 34882634233 34894279243 :=
  .leaf slice bounds.1

end Direct300.S2997
