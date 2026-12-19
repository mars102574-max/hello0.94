import Direct300.Schedule

namespace Direct300.S0033

def slice : Slice := ⟨147815395, 152141048, 375787683, 387483118, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 270354 := by decide +kernel

def plan : Schedule 147815395 152141048 375787683 387483118 :=
  .leaf slice bounds.1

end Direct300.S0033
