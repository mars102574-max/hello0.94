import Direct300.Schedule

namespace Direct300.S6323

def slice : Slice := ⟨22047116850, 22050445585, 73611866427, 73623510375, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208046 := by decide +kernel

def plan : Schedule 22047116850 22050445585 73611866427 73623510375 :=
  .leaf slice bounds.1

end Direct300.S6323
