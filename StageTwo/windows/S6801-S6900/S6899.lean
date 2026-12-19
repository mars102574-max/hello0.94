import Direct300.Schedule

namespace Direct300.S6899

def slice : Slice := ⟨23960800859, 23964117036, 80318781285, 80330425234, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207262 := by decide +kernel

def plan : Schedule 23960800859 23964117036 80318781285 80330425234 :=
  .leaf slice bounds.1

end Direct300.S6899
