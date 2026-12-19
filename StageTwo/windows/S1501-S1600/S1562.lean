import Direct300.Schedule

namespace Direct300.S1562

def slice : Slice := ⟨5811988782, 5815532767, 18172045703, 18183690713, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221500 := by decide +kernel

def plan : Schedule 5811988782 5815532767 18172045703 18183690713 :=
  .leaf slice bounds.1

end Direct300.S1562
