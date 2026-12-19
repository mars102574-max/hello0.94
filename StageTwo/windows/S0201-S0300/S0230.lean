import Direct300.Schedule

namespace Direct300.S0230

def slice : Slice := ⟨940700372, 944591923, 2668596496, 2680256760, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 243222 := by decide +kernel

def plan : Schedule 940700372 944591923 2668596496 2680256760 :=
  .leaf slice bounds.1

end Direct300.S0230
