import Direct300.Schedule

namespace Direct300.S2824

def slice : Slice := ⟨10218705233, 10222154951, 32868047600, 32879692609, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215608 := by decide +kernel

def plan : Schedule 10218705233 10222154951 32868047600 32879692609 :=
  .leaf slice bounds.1

end Direct300.S2824
