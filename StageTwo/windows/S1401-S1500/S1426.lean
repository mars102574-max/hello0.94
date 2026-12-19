import Direct300.Schedule

namespace Direct300.S1426

def slice : Slice := ⟨5328999546, 5332558481, 16588324421, 16599969428, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222434 := by decide +kernel

def plan : Schedule 5328999546 5332558481 16588324421 16599969428 :=
  .leaf slice bounds.1

end Direct300.S1426
