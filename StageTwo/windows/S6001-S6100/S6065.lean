import Direct300.Schedule

namespace Direct300.S6065

def slice : Slice := ⟨21187527694, 21190862463, 70607727480, 70619371431, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208424 := by decide +kernel

def plan : Schedule 21187527694 21190862463 70607727480 70619371431 :=
  .leaf slice bounds.1

end Direct300.S6065
