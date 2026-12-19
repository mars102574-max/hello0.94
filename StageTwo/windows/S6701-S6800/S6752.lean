import Direct300.Schedule

namespace Direct300.S6752

def slice : Slice := ⟨23473094774, 23476414045, 78607120721, 78618764671, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207455 := by decide +kernel

def plan : Schedule 23473094774 23476414045 78607120721 78618764671 :=
  .leaf slice bounds.1

end Direct300.S6752
