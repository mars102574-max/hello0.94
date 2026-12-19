import Direct300.Schedule

namespace Direct300.S6428

def slice : Slice := ⟨22396509937, 22399836293, 74834481113, 74846125064, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207898 := by decide +kernel

def plan : Schedule 22396509937 22399836293 74834481113 74846125064 :=
  .leaf slice bounds.1

end Direct300.S6428
