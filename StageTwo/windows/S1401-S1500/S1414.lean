import Direct300.Schedule

namespace Direct300.S1414

def slice : Slice := ⟨5286283275, 5289843604, 16448584308, 16460229317, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222521 := by decide +kernel

def plan : Schedule 5286283275 5289843604 16448584308 16460229317 :=
  .leaf slice bounds.1

end Direct300.S1414
