import Direct300.Schedule

namespace Direct300.S7349

def slice : Slice := ⟨25451026931, 25454334064, 85558558516, 85570202465, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206696 := by decide +kernel

def plan : Schedule 25451026931 25454334064 85558558516 85570202465 :=
  .leaf slice bounds.1

end Direct300.S7349
