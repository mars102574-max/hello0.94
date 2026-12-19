import Direct300.Schedule

namespace Direct300.S1645

def slice : Slice := ⟨6105790089, 6109325631, 19138581486, 19150226495, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220972 := by decide +kernel

def plan : Schedule 6105790089 6109325631 19138581486 19150226495 :=
  .leaf slice bounds.1

end Direct300.S1645
