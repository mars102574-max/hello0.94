import Direct300.Schedule

namespace Direct300.S6462

def slice : Slice := ⟨22509593455, 22512919049, 75230375396, 75242019345, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207850 := by decide +kernel

def plan : Schedule 22509593455 22512919049 75230375396 75242019345 :=
  .leaf slice bounds.1

end Direct300.S6462
