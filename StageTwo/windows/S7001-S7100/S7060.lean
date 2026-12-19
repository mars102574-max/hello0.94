import Direct300.Schedule

namespace Direct300.S7060

def slice : Slice := ⟨24494439671, 24497752541, 82193457140, 82205101090, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207055 := by decide +kernel

def plan : Schedule 24494439671 24497752541 82193457140 82205101090 :=
  .leaf slice bounds.1

end Direct300.S7060
