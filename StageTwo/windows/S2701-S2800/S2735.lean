import Direct300.Schedule

namespace Direct300.S2735

def slice : Slice := ⟨9911457887, 9914912577, 31831641761, 31843286771, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215919 := by decide +kernel

def plan : Schedule 9911457887 9914912577 31831641761 31843286771 :=
  .leaf slice bounds.1

end Direct300.S2735
