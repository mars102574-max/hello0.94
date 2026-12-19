import Direct300.Schedule

namespace Direct300.S4958

def slice : Slice := ⟨17480194454, 17483558715, 57717875488, 57729519436, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210267 := by decide +kernel

def plan : Schedule 17480194454 17483558715 57717875488 57729519436 :=
  .leaf slice bounds.1

end Direct300.S4958
