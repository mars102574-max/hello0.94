import Direct300.Schedule

namespace Direct300.S0433

def slice : Slice := ⟨1716840540, 1720602620, 5034753353, 5046385321, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235130 := by decide +kernel

def plan : Schedule 1716840540 1720602620 5034753353 5046385321 :=
  .leaf slice bounds.1

end Direct300.S0433
