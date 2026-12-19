import Direct300.Schedule

namespace Direct300.S7424

def slice : Slice := ⟨25699008207, 25702313891, 86431854725, 86443498672, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206606 := by decide +kernel

def plan : Schedule 25699008207 25702313891 86431854725 86443498672 :=
  .leaf slice bounds.1

end Direct300.S7424
