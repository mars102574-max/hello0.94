import Direct300.Schedule

namespace Direct300.S0351

def slice : Slice := ⟨1406324251, 1410134563, 4079488715, 4091148982, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 238145 := by decide +kernel

def plan : Schedule 1406324251 1410134563 4079488715 4091148982 :=
  .leaf slice bounds.1

end Direct300.S0351
