import Direct300.Schedule

namespace Direct300.S6064

def slice : Slice := ⟨21184192901, 21187527694, 70596083529, 70607727480, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208425 := by decide +kernel

def plan : Schedule 21184192901 21187527694 70596083529 70607727480 :=
  .leaf slice bounds.1

end Direct300.S6064
