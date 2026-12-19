import Direct300.Schedule

namespace Direct300.S4002

def slice : Slice := ⟨14249167671, 14252564155, 46585868707, 46597513717, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212281 := by decide +kernel

def plan : Schedule 14249167671 14252564155 46585868707 46597513717 :=
  .leaf slice bounds.1

end Direct300.S4002
