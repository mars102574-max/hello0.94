import Direct300.Schedule

namespace Direct300.S6112

def slice : Slice := ⟨21344236036, 21347569685, 71154993101, 71166637050, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208354 := by decide +kernel

def plan : Schedule 21344236036 21347569685 71154993101 71166637050 :=
  .leaf slice bounds.1

end Direct300.S6112
