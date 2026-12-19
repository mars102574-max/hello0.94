import Direct300.Schedule

namespace Direct300.S4194

def slice : Slice := ⟨14900615166, 14904004616, 48821710519, 48833355526, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211841 := by decide +kernel

def plan : Schedule 14900615166 14904004616 48821710519 48833355526 :=
  .leaf slice bounds.1

end Direct300.S4194
