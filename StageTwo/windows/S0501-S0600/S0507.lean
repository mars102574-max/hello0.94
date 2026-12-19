import Direct300.Schedule

namespace Direct300.S0507

def slice : Slice := ⟨1994154750, 1997888086, 5895519105, 5907151075, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233334 := by decide +kernel

def plan : Schedule 1994154750 1997888086 5895519105 5907151075 :=
  .leaf slice bounds.1

end Direct300.S0507
