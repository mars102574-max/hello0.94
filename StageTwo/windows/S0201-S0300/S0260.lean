import Direct300.Schedule

namespace Direct300.S0260

def slice : Slice := ⟨1057092091, 1060959727, 3018404484, 3030064750, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 241728 := by decide +kernel

def plan : Schedule 1057092091 1060959727 3018404484 3030064750 :=
  .leaf slice bounds.1

end Direct300.S0260
