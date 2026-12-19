import Direct300.Schedule

namespace Direct300.S7734

def slice : Slice := ⟨26722863770, 26726163629, 90041479040, 90053122987, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206242 := by decide +kernel

def plan : Schedule 26722863770 26726163629 90041479040 90053122987 :=
  .leaf slice bounds.1

end Direct300.S7734
