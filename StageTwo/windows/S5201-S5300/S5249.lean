import Direct300.Schedule

namespace Direct300.S5249

def slice : Slice := ⟨18457964182, 18461320045, 61106264765, 61117908715, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209742 := by decide +kernel

def plan : Schedule 18457964182 18461320045 61106264765 61117908715 :=
  .leaf slice bounds.1

end Direct300.S5249
