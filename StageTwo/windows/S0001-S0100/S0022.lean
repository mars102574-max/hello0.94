import Direct300.Schedule

namespace Direct300.S0022

def slice : Slice := ⟨99670281, 104096693, 247137905, 258833337, 11695432⟩

theorem bounds : slice.Valid ∧ slice.pages = 276651 := by decide +kernel

def plan : Schedule 99670281 104096693 247137905 258833337 :=
  .leaf slice bounds.1

end Direct300.S0022
