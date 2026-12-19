import Direct300.Schedule

namespace Direct300.S6528

def slice : Slice := ⟨22729034946, 22732359075, 75998876054, 76010520005, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207759 := by decide +kernel

def plan : Schedule 22729034946 22732359075 75998876054 76010520005 :=
  .leaf slice bounds.1

end Direct300.S6528
