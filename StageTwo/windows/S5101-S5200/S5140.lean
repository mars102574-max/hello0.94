import Direct300.Schedule

namespace Direct300.S5140

def slice : Slice := ⟨18092006049, 18095364997, 59837074282, 59848718230, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209935 := by decide +kernel

def plan : Schedule 18092006049 18095364997 59837074282 59848718230 :=
  .leaf slice bounds.1

end Direct300.S5140
