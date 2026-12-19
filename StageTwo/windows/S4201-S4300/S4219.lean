import Direct300.Schedule

namespace Direct300.S4219

def slice : Slice := ⟨14985340744, 14988729305, 49112835753, 49124480763, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211786 := by decide +kernel

def plan : Schedule 14985340744 14988729305 49112835753 49124480763 :=
  .leaf slice bounds.1

end Direct300.S4219
