import Direct300.Schedule

namespace Direct300.S9222

def slice : Slice := ⟨31614009394, 31617284427, 107367675754, 107379319704, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204690 := by decide +kernel

def plan : Schedule 31614009394 31617284427 107367675754 107379319704 :=
  .leaf slice bounds.1

end Direct300.S9222
