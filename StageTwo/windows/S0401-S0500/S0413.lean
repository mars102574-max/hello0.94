import Direct300.Schedule

namespace Direct300.S0413

def slice : Slice := ⟨1641508340, 1645279120, 4802113960, 4813745931, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 235674 := by decide +kernel

def plan : Schedule 1641508340 1645279120 4802113960 4813745931 :=
  .leaf slice bounds.1

end Direct300.S0413
