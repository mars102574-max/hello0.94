import Direct300.Schedule

namespace Direct300.S7113

def slice : Slice := ⟨24669993884, 24673305683, 82810586458, 82822230408, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206988 := by decide +kernel

def plan : Schedule 24669993884 24673305683 82810586458 82822230408 :=
  .leaf slice bounds.1

end Direct300.S7113
