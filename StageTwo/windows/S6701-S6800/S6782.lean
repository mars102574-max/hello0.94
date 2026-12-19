import Direct300.Schedule

namespace Direct300.S6782

def slice : Slice := ⟨23572663651, 23575982285, 78956439203, 78968083154, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207415 := by decide +kernel

def plan : Schedule 23572663651 23575982285 78956439203 78968083154 :=
  .leaf slice bounds.1

end Direct300.S6782
