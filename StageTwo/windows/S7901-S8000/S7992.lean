import Direct300.Schedule

namespace Direct300.S7992

def slice : Slice := ⟨27573625511, 27576920713, 93045617987, 93057261936, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205951 := by decide +kernel

def plan : Schedule 27573625511 27576920713 93045617987 93057261936 :=
  .leaf slice bounds.1

end Direct300.S7992
