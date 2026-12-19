import Direct300.Schedule

namespace Direct300.S2532

def slice : Slice := ⟨9208945780, 9212412501, 29467704848, 29479349858, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216671 := by decide +kernel

def plan : Schedule 9208945780 9212412501 29467704848 29479349858 :=
  .leaf slice bounds.1

end Direct300.S2532
