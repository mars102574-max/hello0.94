import Direct300.Schedule

namespace Direct300.S0895

def slice : Slice := ⟨3421319256, 3424952484, 10408723317, 10420355286, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227077 := by decide +kernel

def plan : Schedule 3421319256 3424952484 10408723317 10420355286 :=
  .leaf slice bounds.1

end Direct300.S0895
