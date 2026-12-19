import Direct300.Schedule

namespace Direct300.S1714

def slice : Slice := ⟨6349513940, 6353042810, 19942087136, 19953732146, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220555 := by decide +kernel

def plan : Schedule 6349513940 6353042810 19942087136 19953732146 :=
  .leaf slice bounds.1

end Direct300.S1714
