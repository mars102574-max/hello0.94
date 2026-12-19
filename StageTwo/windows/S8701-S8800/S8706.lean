import Direct300.Schedule

namespace Direct300.S8706

def slice : Slice := ⟨29922024549, 29925307665, 101359397861, 101371041809, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205195 := by decide +kernel

def plan : Schedule 29922024549 29925307665 101359397861 101371041809 :=
  .leaf slice bounds.1

end Direct300.S8706
