import Direct300.Schedule

namespace Direct300.S4314

def slice : Slice := ⟨15307096869, 15310482099, 50219111650, 50230756657, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211577 := by decide +kernel

def plan : Schedule 15307096869 15310482099 50219111650 50230756657 :=
  .leaf slice bounds.1

end Direct300.S4314
