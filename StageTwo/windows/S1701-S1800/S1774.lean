import Direct300.Schedule

namespace Direct300.S1774

def slice : Slice := ⟨6561080845, 6564604147, 20640787703, 20652432713, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220207 := by decide +kernel

def plan : Schedule 6561080845 6564604147 20640787703 20652432713 :=
  .leaf slice bounds.1

end Direct300.S1774
