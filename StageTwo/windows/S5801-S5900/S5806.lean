import Direct300.Schedule

namespace Direct300.S5806

def slice : Slice := ⟨20323004376, 20326345488, 67591944586, 67603588532, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208820 := by decide +kernel

def plan : Schedule 20323004376 20326345488 67591944586 67603588532 :=
  .leaf slice bounds.1

end Direct300.S5806
