import Direct300.Schedule

namespace Direct300.S0285

def slice : Slice := ⟨1153566657, 1157416575, 3309911139, 3321571405, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 240620 := by decide +kernel

def plan : Schedule 1153566657 1157416575 3309911139 3321571405 :=
  .leaf slice bounds.1

end Direct300.S0285
