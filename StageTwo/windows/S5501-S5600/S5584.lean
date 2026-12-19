import Direct300.Schedule

namespace Direct300.S5584

def slice : Slice := ⟨19580647736, 19583994536, 65006987814, 65018631765, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209175 := by decide +kernel

def plan : Schedule 19580647736 19583994536 65006987814 65018631765 :=
  .leaf slice bounds.1

end Direct300.S5584
