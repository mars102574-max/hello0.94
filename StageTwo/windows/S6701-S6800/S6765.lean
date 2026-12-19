import Direct300.Schedule

namespace Direct300.S6765

def slice : Slice := ⟨23516243635, 23519562630, 78758492064, 78770136015, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207438 := by decide +kernel

def plan : Schedule 23516243635 23519562630 78758492064 78770136015 :=
  .leaf slice bounds.1

end Direct300.S6765
