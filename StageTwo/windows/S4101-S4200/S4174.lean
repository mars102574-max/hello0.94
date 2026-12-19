import Direct300.Schedule

namespace Direct300.S4174

def slice : Slice := ⟨14832818637, 14836208804, 48588810330, 48600455340, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211886 := by decide +kernel

def plan : Schedule 14832818637 14836208804 48588810330 48600455340 :=
  .leaf slice bounds.1

end Direct300.S4174
