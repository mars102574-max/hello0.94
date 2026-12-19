import Direct300.Schedule

namespace Direct300.S0325

def slice : Slice := ⟨1307062525, 1310887376, 3776321790, 3787982057, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 239054 := by decide +kernel

def plan : Schedule 1307062525 1310887376 3776321790 3787982057 :=
  .leaf slice bounds.1

end Direct300.S0325
