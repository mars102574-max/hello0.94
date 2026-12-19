import Direct300.Schedule

namespace Direct300.S0316

def slice : Slice := ⟨1272612326, 1276442509, 3671379396, 3683039660, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 239387 := by decide +kernel

def plan : Schedule 1272612326 1276442509 3671379396 3683039660 :=
  .leaf slice bounds.1

end Direct300.S0316
