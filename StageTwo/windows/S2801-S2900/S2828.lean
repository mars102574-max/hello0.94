import Direct300.Schedule

namespace Direct300.S2828

def slice : Slice := ⟨10232503776, 10235953275, 32914627638, 32926272648, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215594 := by decide +kernel

def plan : Schedule 10232503776 10235953275 32914627638 32926272648 :=
  .leaf slice bounds.1

end Direct300.S2828
