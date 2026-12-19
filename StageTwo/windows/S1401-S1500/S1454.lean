import Direct300.Schedule

namespace Direct300.S1454

def slice : Slice := ⟨5428606360, 5432162094, 16914384683, 16926029693, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222234 := by decide +kernel

def plan : Schedule 5428606360 5432162094 16914384683 16926029693 :=
  .leaf slice bounds.1

end Direct300.S1454
