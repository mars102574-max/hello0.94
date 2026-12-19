import Direct300.Schedule

namespace Direct300.S5152

def slice : Slice := ⟨18132311541, 18135670146, 59976801674, 59988445622, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209913 := by decide +kernel

def plan : Schedule 18132311541 18135670146 59976801674 59988445622 :=
  .leaf slice bounds.1

end Direct300.S5152
