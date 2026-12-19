import Direct300.Schedule

namespace Direct300.S5790

def slice : Slice := ⟨20269543160, 20272884674, 67405641395, 67417285342, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208845 := by decide +kernel

def plan : Schedule 20269543160 20272884674 67405641395 67417285342 :=
  .leaf slice bounds.1

end Direct300.S5790
