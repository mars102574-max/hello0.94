import Direct300.Schedule

namespace Direct300.S4855

def slice : Slice := ⟨17133514849, 17136882212, 56518548700, 56530192648, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210461 := by decide +kernel

def plan : Schedule 17133514849 17136882212 56518548700 56530192648 :=
  .leaf slice bounds.1

end Direct300.S4855
