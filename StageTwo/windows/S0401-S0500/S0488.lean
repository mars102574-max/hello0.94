import Direct300.Schedule

namespace Direct300.S0488

def slice : Slice := ⟨1923152622, 1926892878, 5674511680, 5686143650, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233766 := by decide +kernel

def plan : Schedule 1923152622 1926892878 5674511680 5686143650 :=
  .leaf slice bounds.1

end Direct300.S0488
