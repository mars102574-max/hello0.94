import Direct300.Schedule

namespace Direct300.S0112

def slice : Slice := ⟨474243924, 478277841, 1293648797, 1305297309, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 252120 := by decide +kernel

def plan : Schedule 474243924 478277841 1293648797 1305297309 :=
  .leaf slice bounds.1

end Direct300.S0112
