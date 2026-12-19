import Direct300.Schedule

namespace Direct300.S5405

def slice : Slice := ⟨18981144087, 18984495654, 62922720873, 62934364823, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209473 := by decide +kernel

def plan : Schedule 18981144087 18984495654 62922720873 62934364823 :=
  .leaf slice bounds.1

end Direct300.S5405
