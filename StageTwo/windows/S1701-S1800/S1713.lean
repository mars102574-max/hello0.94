import Direct300.Schedule

namespace Direct300.S1713

def slice : Slice := ⟨6345984975, 6349513940, 19930442126, 19942087136, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220561 := by decide +kernel

def plan : Schedule 6345984975 6349513940 19930442126 19942087136 :=
  .leaf slice bounds.1

end Direct300.S1713
