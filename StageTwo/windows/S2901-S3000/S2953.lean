import Direct300.Schedule

namespace Direct300.S2953

def slice : Slice := ⟨10663272925, 10666715732, 34370253816, 34381898826, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215176 := by decide +kernel

def plan : Schedule 10663272925 10666715732 34370253816 34381898826 :=
  .leaf slice bounds.1

end Direct300.S2953
