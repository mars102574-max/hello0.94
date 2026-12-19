import Direct300.Schedule

namespace Direct300.S7567

def slice : Slice := ⟨26171527343, 26174830309, 88096939486, 88108583438, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206436 := by decide +kernel

def plan : Schedule 26171527343 26174830309 88096939486 88108583438 :=
  .leaf slice bounds.1

end Direct300.S7567
