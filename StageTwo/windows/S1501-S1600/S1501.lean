import Direct300.Schedule

namespace Direct300.S1501

def slice : Slice := ⟨5595604938, 5599155446, 17461700126, 17473345136, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221907 := by decide +kernel

def plan : Schedule 5595604938 5599155446 17461700126 17473345136 :=
  .leaf slice bounds.1

end Direct300.S1501
