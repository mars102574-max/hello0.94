import Direct300.Schedule

namespace Direct300.S7423

def slice : Slice := ⟨25695702503, 25699008207, 86420210773, 86431854725, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206607 := by decide +kernel

def plan : Schedule 25695702503 25699008207 86420210773 86431854725 :=
  .leaf slice bounds.1

end Direct300.S7423
