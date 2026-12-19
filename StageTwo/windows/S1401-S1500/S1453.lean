import Direct300.Schedule

namespace Direct300.S1453

def slice : Slice := ⟨5425050513, 5428606360, 16902739674, 16914384683, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222241 := by decide +kernel

def plan : Schedule 5425050513 5428606360 16902739674 16914384683 :=
  .leaf slice bounds.1

end Direct300.S1453
