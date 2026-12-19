import Direct300.Schedule

namespace Direct300.S4447

def slice : Slice := ⟨15757008467, 15760388859, 51767817342, 51779461288, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211275 := by decide +kernel

def plan : Schedule 15757008467 15760388859 51767817342 51779461288 :=
  .leaf slice bounds.1

end Direct300.S4447
