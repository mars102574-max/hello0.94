import Direct300.Schedule

namespace Direct300.S1366

def slice : Slice := ⟨5115248576, 5118814610, 15889623856, 15901268866, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222878 := by decide +kernel

def plan : Schedule 5115248576 5118814610 15889623856 15901268866 :=
  .leaf slice bounds.1

end Direct300.S1366
