import Direct300.Schedule

namespace Direct300.S4019

def slice : Slice := ⟨14306902791, 14310298637, 46783833870, 46795478877, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212241 := by decide +kernel

def plan : Schedule 14306902791 14310298637 46783833870 46795478877 :=
  .leaf slice bounds.1

end Direct300.S4019
