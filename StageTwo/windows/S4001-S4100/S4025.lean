import Direct300.Schedule

namespace Direct300.S4025

def slice : Slice := ⟨14327277308, 14330672930, 46853703925, 46865348935, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212227 := by decide +kernel

def plan : Schedule 14327277308 14330672930 46853703925 46865348935 :=
  .leaf slice bounds.1

end Direct300.S4025
