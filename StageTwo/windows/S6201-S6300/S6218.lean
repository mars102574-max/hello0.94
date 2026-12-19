import Direct300.Schedule

namespace Direct300.S6218

def slice : Slice := ⟨21697471641, 21700802798, 72389251741, 72400895687, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208198 := by decide +kernel

def plan : Schedule 21697471641 21700802798 72389251741 72400895687 :=
  .leaf slice bounds.1

end Direct300.S6218
