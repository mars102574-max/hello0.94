import Direct300.Schedule

namespace Direct300.S0146

def slice : Slice := ⟨610441557, 614420328, 1689698259, 1701346772, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 248674 := by decide +kernel

def plan : Schedule 610441557 614420328 1689698259 1701346772 :=
  .leaf slice bounds.1

end Direct300.S0146
