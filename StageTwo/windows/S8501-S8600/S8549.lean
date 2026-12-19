import Direct300.Schedule

namespace Direct300.S8549

def slice : Slice := ⟨29406373464, 29409659143, 99531297804, 99542941753, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205355 := by decide +kernel

def plan : Schedule 29406373464 29409659143 99531297804 99542941753 :=
  .leaf slice bounds.1

end Direct300.S8549
