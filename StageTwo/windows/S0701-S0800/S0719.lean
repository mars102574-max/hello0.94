import Direct300.Schedule

namespace Direct300.S0719

def slice : Slice := ⟨2778645674, 2782316850, 8361496666, 8373128634, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229449 := by decide +kernel

def plan : Schedule 2778645674 2782316850 8361496666 8373128634 :=
  .leaf slice bounds.1

end Direct300.S0719
