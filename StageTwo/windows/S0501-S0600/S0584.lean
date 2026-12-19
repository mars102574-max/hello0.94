import Direct300.Schedule

namespace Direct300.S0584

def slice : Slice := ⟨2280631201, 2284339136, 6791180764, 6802812733, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231746 := by decide +kernel

def plan : Schedule 2280631201 2284339136 6791180764 6802812733 :=
  .leaf slice bounds.1

end Direct300.S0584
