import Direct300.Schedule

namespace Direct300.S0124

def slice : Slice := ⟨522531107, 526543672, 1433430958, 1445079473, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 250786 := by decide +kernel

def plan : Schedule 522531107 526543672 1433430958 1445079473 :=
  .leaf slice bounds.1

end Direct300.S0124
