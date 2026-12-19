import Direct300.Schedule

namespace Direct300.S4305

def slice : Slice := ⟨15276628233, 15280013776, 50114306564, 50125951575, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211597 := by decide +kernel

def plan : Schedule 15276628233 15280013776 50114306564 50125951575 :=
  .leaf slice bounds.1

end Direct300.S4305
