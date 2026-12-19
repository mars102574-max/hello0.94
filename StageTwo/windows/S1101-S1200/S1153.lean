import Direct300.Schedule

namespace Direct300.S1153

def slice : Slice := ⟨4352916749, 4356507017, 13409771480, 13421403449, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224392 := by decide +kernel

def plan : Schedule 4352916749 4356507017 13409771480 13421403449 :=
  .leaf slice bounds.1

end Direct300.S1153
