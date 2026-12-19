import Direct300.Schedule

namespace Direct300.S4446

def slice : Slice := ⟨15753628041, 15757008467, 51756173392, 51767817342, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211277 := by decide +kernel

def plan : Schedule 15753628041 15757008467 51756173392 51767817342 :=
  .leaf slice bounds.1

end Direct300.S4446
