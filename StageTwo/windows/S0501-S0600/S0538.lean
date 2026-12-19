import Direct300.Schedule

namespace Direct300.S0538

def slice : Slice := ⟨2109725834, 2113448467, 6256110162, 6267742131, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232665 := by decide +kernel

def plan : Schedule 2109725834 2113448467 6256110162 6267742131 :=
  .leaf slice bounds.1

end Direct300.S0538
