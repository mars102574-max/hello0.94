import Direct300.Schedule

namespace Direct300.S1018

def slice : Slice := ⟨3866834895, 3870446159, 11839455582, 11851087550, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225704 := by decide +kernel

def plan : Schedule 3866834895 3870446159 11839455582 11851087550 :=
  .leaf slice bounds.1

end Direct300.S1018
