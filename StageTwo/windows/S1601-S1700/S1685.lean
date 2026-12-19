import Direct300.Schedule

namespace Direct300.S1685

def slice : Slice := ⟨6247135310, 6250666948, 19604381861, 19616026870, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220728 := by decide +kernel

def plan : Schedule 6247135310 6250666948 19604381861 19616026870 :=
  .leaf slice bounds.1

end Direct300.S1685
