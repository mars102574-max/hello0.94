import Direct300.Schedule

namespace Direct300.S1553

def slice : Slice := ⟨5780088199, 5783633128, 18067240618, 18078885626, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221559 := by decide +kernel

def plan : Schedule 5780088199 5783633128 18067240618 18078885626 :=
  .leaf slice bounds.1

end Direct300.S1553
