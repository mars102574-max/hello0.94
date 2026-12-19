import Direct300.Schedule

namespace Direct300.S7127

def slice : Slice := ⟨24716357237, 24719668754, 82973601748, 82985245697, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206970 := by decide +kernel

def plan : Schedule 24716357237 24719668754 82973601748 82985245697 :=
  .leaf slice bounds.1

end Direct300.S7127
