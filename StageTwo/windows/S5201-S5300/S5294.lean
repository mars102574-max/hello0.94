import Direct300.Schedule

namespace Direct300.S5294

def slice : Slice := ⟨18608950406, 18612305016, 61630242488, 61641886437, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209664 := by decide +kernel

def plan : Schedule 18608950406 18612305016 61630242488 61641886437 :=
  .leaf slice bounds.1

end Direct300.S5294
