import Direct300.Schedule

namespace Direct300.S0046

def slice : Slice := ⟨203543760, 207790473, 527828331, 539523767, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 265420 := by decide +kernel

def plan : Schedule 203543760 207790473 527828331 539523767 :=
  .leaf slice bounds.1

end Direct300.S0046
