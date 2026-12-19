import Direct300.Schedule

namespace Direct300.S2152

def slice : Slice := ⟨7886851355, 7890343715, 25042601266, 25054246276, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218273 := by decide +kernel

def plan : Schedule 7886851355 7890343715 25042601266 25054246276 :=
  .leaf slice bounds.1

end Direct300.S2152
