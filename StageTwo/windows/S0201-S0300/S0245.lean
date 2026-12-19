import Direct300.Schedule

namespace Direct300.S0245

def slice : Slice := ⟨998986052, 1002865243, 2843500489, 2855160755, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 242450 := by decide +kernel

def plan : Schedule 998986052 1002865243 2843500489 2855160755 :=
  .leaf slice bounds.1

end Direct300.S0245
