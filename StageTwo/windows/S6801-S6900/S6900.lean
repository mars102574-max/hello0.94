import Direct300.Schedule

namespace Direct300.S6900

def slice : Slice := ⟨23964117036, 23967433192, 80330425234, 80342069182, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207260 := by decide +kernel

def plan : Schedule 23964117036 23967433192 80330425234 80342069182 :=
  .leaf slice bounds.1

end Direct300.S6900
