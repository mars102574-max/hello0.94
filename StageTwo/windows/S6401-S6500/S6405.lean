import Direct300.Schedule

namespace Direct300.S6405

def slice : Slice := ⟨22319997549, 22323324422, 74566670277, 74578314226, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207930 := by decide +kernel

def plan : Schedule 22319997549 22323324422 74566670277 74578314226 :=
  .leaf slice bounds.1

end Direct300.S6405
