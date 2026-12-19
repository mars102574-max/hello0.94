import Direct300.Schedule

namespace Direct300.S4033

def slice : Slice := ⟨14354441239, 14357836563, 46946863999, 46958509009, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212208 := by decide +kernel

def plan : Schedule 14354441239 14357836563 46946863999 46958509009 :=
  .leaf slice bounds.1

end Direct300.S4033
