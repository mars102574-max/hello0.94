import Direct300.Schedule

namespace Direct300.S5448

def slice : Slice := ⟨19125237045, 19128587451, 63423410695, 63435054644, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209401 := by decide +kernel

def plan : Schedule 19125237045 19128587451 63423410695 63435054644 :=
  .leaf slice bounds.1

end Direct300.S5448
