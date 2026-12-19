import Direct300.Schedule

namespace Direct300.S0894

def slice : Slice := ⟨3417685836, 3421319256, 10397091348, 10408723317, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227089 := by decide +kernel

def plan : Schedule 3417685836 3421319256 10397091348 10408723317 :=
  .leaf slice bounds.1

end Direct300.S0894
