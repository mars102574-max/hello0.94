import Direct300.Schedule

namespace Direct300.S0021

def slice : Slice := ⟨95231974, 99670281, 235442468, 247137905, 11695437⟩

theorem bounds : slice.Valid ∧ slice.pages = 277395 := by decide +kernel

def plan : Schedule 95231974 99670281 235442468 247137905 :=
  .leaf slice bounds.1

end Direct300.S0021
