import Direct300.Schedule

namespace Direct300.S1132

def slice : Slice := ⟨4277487300, 4281080652, 13165500117, 13177132085, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224585 := by decide +kernel

def plan : Schedule 4277487300 4281080652 13165500117 13177132085 :=
  .leaf slice bounds.1

end Direct300.S1132
