import Direct300.Schedule

namespace Direct300.S7212

def slice : Slice := ⟨24997764830, 25001074651, 83963337450, 83974981396, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206864 := by decide +kernel

def plan : Schedule 24997764830 25001074651 83963337450 83974981396 :=
  .leaf slice bounds.1

end Direct300.S7212
