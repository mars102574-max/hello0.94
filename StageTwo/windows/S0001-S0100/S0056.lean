import Direct300.Schedule

namespace Direct300.S0056

def slice : Slice := ⟨245798635, 250000000, 644782674, 656478109, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 262586 := by decide +kernel

def plan : Schedule 245798635 250000000 644782674 656478109 :=
  .leaf slice bounds.1

end Direct300.S0056
