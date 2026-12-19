import Direct300.Schedule

namespace Direct300.S7022

def slice : Slice := ⟨24368535559, 24371849202, 81750987062, 81762631012, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207103 := by decide +kernel

def plan : Schedule 24368535559 24371849202 81750987062 81762631012 :=
  .leaf slice bounds.1

end Direct300.S7022
