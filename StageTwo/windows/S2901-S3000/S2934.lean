import Direct300.Schedule

namespace Direct300.S2934

def slice : Slice := ⟨10597849638, 10601293442, 34148998637, 34160643647, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215238 := by decide +kernel

def plan : Schedule 10597849638 10601293442 34148998637 34160643647 :=
  .leaf slice bounds.1

end Direct300.S2934
