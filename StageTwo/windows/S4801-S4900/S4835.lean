import Direct300.Schedule

namespace Direct300.S4835

def slice : Slice := ⟨17066161183, 17069529156, 56285669712, 56297313659, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210499 := by decide +kernel

def plan : Schedule 17066161183 17069529156 56285669712 56297313659 :=
  .leaf slice bounds.1

end Direct300.S4835
