import Direct300.Schedule

namespace Direct300.S0899

def slice : Slice := ⟨3435851020, 3439483483, 10455251196, 10466883164, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 227029 := by decide +kernel

def plan : Schedule 3435851020 3439483483 10455251196 10466883164 :=
  .leaf slice bounds.1

end Direct300.S0899
