import Direct300.Schedule

namespace Direct300.S2495

def slice : Slice := ⟨9080633411, 9084102438, 29036839497, 29048484508, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216815 := by decide +kernel

def plan : Schedule 9080633411 9084102438 29036839497 29048484508 :=
  .leaf slice bounds.1

end Direct300.S2495
