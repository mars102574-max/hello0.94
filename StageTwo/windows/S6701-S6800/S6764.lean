import Direct300.Schedule

namespace Direct300.S6764

def slice : Slice := ⟨23512924620, 23516243635, 78746848116, 78758492064, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207439 := by decide +kernel

def plan : Schedule 23512924620 23516243635 78746848116 78758492064 :=
  .leaf slice bounds.1

end Direct300.S6764
