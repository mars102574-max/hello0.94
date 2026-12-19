import Direct300.Schedule

namespace Direct300.S4563

def slice : Slice := ⟨16148912577, 16152289137, 53118515473, 53130159422, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211035 := by decide +kernel

def plan : Schedule 16148912577 16152289137 53118515473 53130159422 :=
  .leaf slice bounds.1

end Direct300.S4563
