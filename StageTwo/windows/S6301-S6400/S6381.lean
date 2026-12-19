import Direct300.Schedule

namespace Direct300.S6381

def slice : Slice := ⟨22240145817, 22243473232, 74287215495, 74298859441, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207964 := by decide +kernel

def plan : Schedule 22240145817 22243473232 74287215495 74298859441 :=
  .leaf slice bounds.1

end Direct300.S6381
