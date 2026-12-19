import Direct300.Schedule

namespace Direct300.S0485

def slice : Slice := ⟨1911929618, 1915670993, 5639615774, 5651247743, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233836 := by decide +kernel

def plan : Schedule 1911929618 1915670993 5639615774 5651247743 :=
  .leaf slice bounds.1

end Direct300.S0485
