import Direct300.Schedule

namespace Direct300.S0583

def slice : Slice := ⟨2276922960, 2280631201, 6779548795, 6791180764, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231766 := by decide +kernel

def plan : Schedule 2276922960 2280631201 6779548795 6791180764 :=
  .leaf slice bounds.1

end Direct300.S0583
