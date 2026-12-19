import Direct300.Schedule

namespace Direct300.S5561

def slice : Slice := ⟨19503664113, 19507011516, 64739176977, 64750820928, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209213 := by decide +kernel

def plan : Schedule 19503664113 19507011516 64739176977 64750820928 :=
  .leaf slice bounds.1

end Direct300.S5561
