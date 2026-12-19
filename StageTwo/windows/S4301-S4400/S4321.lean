import Direct300.Schedule

namespace Direct300.S4321

def slice : Slice := ⟨15330792756, 15334177745, 50300626713, 50312271725, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211562 := by decide +kernel

def plan : Schedule 15330792756 15334177745 50300626713 50312271725 :=
  .leaf slice bounds.1

end Direct300.S4321
