import Direct300.Schedule

namespace Direct300.S6164

def slice : Slice := ⟨21517554429, 21520886850, 71760478473, 71772122421, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208277 := by decide +kernel

def plan : Schedule 21517554429 21520886850 71760478473 71772122421 :=
  .leaf slice bounds.1

end Direct300.S6164
