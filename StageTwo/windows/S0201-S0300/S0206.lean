import Direct300.Schedule

namespace Direct300.S0206

def slice : Slice := ⟨847036513, 850949815, 2388750105, 2400410369, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 244582 := by decide +kernel

def plan : Schedule 847036513 850949815 2388750105 2400410369 :=
  .leaf slice bounds.1

end Direct300.S0206
