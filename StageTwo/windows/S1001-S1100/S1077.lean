import Direct300.Schedule

namespace Direct300.S1077

def slice : Slice := ⟨4079620276, 4083222012, 12525741787, 12537373758, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225109 := by decide +kernel

def plan : Schedule 4079620276 4083222012 12525741787 12537373758 :=
  .leaf slice bounds.1

end Direct300.S1077
