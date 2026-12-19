import Direct300.Schedule

namespace Direct300.S2832

def slice : Slice := ⟨10246301442, 10249750722, 32961207676, 32972852687, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215580 := by decide +kernel

def plan : Schedule 10246301442 10249750722 32961207676 32972852687 :=
  .leaf slice bounds.1

end Direct300.S2832
