import Direct300.Schedule

namespace Direct300.S0153

def slice : Slice := ⟨638263919, 642233105, 1771237854, 1782886365, 11648511⟩

theorem bounds : slice.Valid ∧ slice.pages = 248075 := by decide +kernel

def plan : Schedule 638263919 642233105 1771237854 1782886365 :=
  .leaf slice bounds.1

end Direct300.S0153
