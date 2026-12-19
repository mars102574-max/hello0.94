import Direct300.Schedule

namespace Direct300.S9102

def slice : Slice := ⟨31220894678, 31224171546, 105970401825, 105982045774, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204805 := by decide +kernel

def plan : Schedule 31220894678 31224171546 105970401825 105982045774 :=
  .leaf slice bounds.1

end Direct300.S9102
