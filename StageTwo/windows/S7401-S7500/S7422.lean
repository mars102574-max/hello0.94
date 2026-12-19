import Direct300.Schedule

namespace Direct300.S7422

def slice : Slice := ⟨25692396780, 25695702503, 86408566823, 86420210773, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206608 := by decide +kernel

def plan : Schedule 25692396780 25695702503 86408566823 86420210773 :=
  .leaf slice bounds.1

end Direct300.S7422
