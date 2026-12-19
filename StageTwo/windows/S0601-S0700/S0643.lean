import Direct300.Schedule

namespace Direct300.S0643

def slice : Slice := ⟨2498894620, 2502585454, 7477466973, 7489098941, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 230678 := by decide +kernel

def plan : Schedule 2498894620 2502585454 7477466973 7489098941 :=
  .leaf slice bounds.1

end Direct300.S0643
