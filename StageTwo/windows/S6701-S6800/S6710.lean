import Direct300.Schedule

namespace Direct300.S6710

def slice : Slice := ⟨23333666127, 23336986295, 78118074846, 78129718794, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207511 := by decide +kernel

def plan : Schedule 23333666127 23336986295 78118074846 78129718794 :=
  .leaf slice bounds.1

end Direct300.S6710
