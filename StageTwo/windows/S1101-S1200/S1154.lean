import Direct300.Schedule

namespace Direct300.S1154

def slice : Slice := ⟨4356507017, 4360097139, 13421403449, 13433035416, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 224383 := by decide +kernel

def plan : Schedule 4356507017 4360097139 13421403449 13433035416 :=
  .leaf slice bounds.1

end Direct300.S1154
