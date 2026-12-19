import Direct300.Schedule

namespace Direct300.S0275

def slice : Slice := ⟨1115029891, 1118886683, 3193308477, 3204968743, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 241050 := by decide +kernel

def plan : Schedule 1115029891 1118886683 3193308477 3204968743 :=
  .leaf slice bounds.1

end Direct300.S0275
