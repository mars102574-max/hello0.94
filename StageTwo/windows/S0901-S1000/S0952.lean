import Direct300.Schedule

namespace Direct300.S0952

def slice : Slice := ⟨3628114113, 3631736778, 11071745586, 11083377556, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226417 := by decide +kernel

def plan : Schedule 3628114113 3631736778 11071745586 11083377556 :=
  .leaf slice bounds.1

end Direct300.S0952
