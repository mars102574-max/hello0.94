import Direct300.Schedule

namespace Direct300.S6261

def slice : Slice := ⟨21840690455, 21844020615, 72889941564, 72901585512, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208135 := by decide +kernel

def plan : Schedule 21840690455 21844020615 72889941564 72901585512 :=
  .leaf slice bounds.1

end Direct300.S6261
