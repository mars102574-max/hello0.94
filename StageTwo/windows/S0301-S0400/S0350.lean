import Direct300.Schedule

namespace Direct300.S0350

def slice : Slice := ⟨1402513402, 1406324251, 4067828447, 4079488715, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 238179 := by decide +kernel

def plan : Schedule 1402513402 1406324251 4067828447 4079488715 :=
  .leaf slice bounds.1

end Direct300.S0350
