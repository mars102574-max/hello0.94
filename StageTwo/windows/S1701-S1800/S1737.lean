import Direct300.Schedule

namespace Direct300.S1737

def slice : Slice := ⟨6430654142, 6434180853, 20209922352, 20221567362, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220420 := by decide +kernel

def plan : Schedule 6430654142 6434180853 20209922352 20221567362 :=
  .leaf slice bounds.1

end Direct300.S1737
