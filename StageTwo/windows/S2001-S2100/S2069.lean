import Direct300.Schedule

namespace Direct300.S2069

def slice : Slice := ⟨7596724554, 7600223171, 24076065481, 24087710490, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218664 := by decide +kernel

def plan : Schedule 7596724554 7600223171 24076065481 24087710490 :=
  .leaf slice bounds.1

end Direct300.S2069
