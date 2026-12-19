import Direct300.Schedule

namespace Direct300.S0890

def slice : Slice := ⟨3403150233, 3406784423, 10350563468, 10362195440, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 227137 := by decide +kernel

def plan : Schedule 3403150233 3406784423 10350563468 10362195440 :=
  .leaf slice bounds.1

end Direct300.S0890
