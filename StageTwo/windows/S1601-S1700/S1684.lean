import Direct300.Schedule

namespace Direct300.S1684

def slice : Slice := ⟨6243603576, 6247135310, 19592736852, 19604381861, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220734 := by decide +kernel

def plan : Schedule 6243603576 6247135310 19592736852 19604381861 :=
  .leaf slice bounds.1

end Direct300.S1684
