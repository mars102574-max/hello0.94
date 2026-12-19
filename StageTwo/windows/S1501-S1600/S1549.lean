import Direct300.Schedule

namespace Direct300.S1549

def slice : Slice := ⟨5765907426, 5769452778, 18020660579, 18032305590, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221585 := by decide +kernel

def plan : Schedule 5765907426 5769452778 18020660579 18032305590 :=
  .leaf slice bounds.1

end Direct300.S1549
