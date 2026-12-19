import Direct300.Schedule

namespace Direct300.S6467

def slice : Slice := ⟨22526221202, 22529546685, 75288595140, 75300239090, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207843 := by decide +kernel

def plan : Schedule 22526221202 22529546685 75288595140 75300239090 :=
  .leaf slice bounds.1

end Direct300.S6467
