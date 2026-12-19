import Direct300.Schedule

namespace Direct300.S0565

def slice : Slice := ⟨2210121654, 2213835501, 6570173342, 6581805311, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232116 := by decide +kernel

def plan : Schedule 2210121654 2213835501 6570173342 6581805311 :=
  .leaf slice bounds.1

end Direct300.S0565
