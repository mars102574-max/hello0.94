import Direct300.Schedule

namespace Direct300.S2040

def slice : Slice := ⟨7495230982, 7498731850, 23738360209, 23750005219, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218805 := by decide +kernel

def plan : Schedule 7495230982 7498731850 23738360209 23750005219 :=
  .leaf slice bounds.1

end Direct300.S2040
