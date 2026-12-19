import Direct300.Schedule

namespace Direct300.S7053

def slice : Slice := ⟨24471249015, 24474562026, 82111949495, 82123593441, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207064 := by decide +kernel

def plan : Schedule 24471249015 24474562026 82111949495 82123593441 :=
  .leaf slice bounds.1

end Direct300.S7053
