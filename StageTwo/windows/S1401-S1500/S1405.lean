import Direct300.Schedule

namespace Direct300.S1405

def slice : Slice := ⟨5254235053, 5257796436, 16343779221, 16355424233, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222587 := by decide +kernel

def plan : Schedule 5254235053 5257796436 16343779221 16355424233 :=
  .leaf slice bounds.1

end Direct300.S1405
