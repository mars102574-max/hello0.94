import Direct300.Schedule

namespace Direct300.S6219

def slice : Slice := ⟨21700802798, 21704133933, 72400895687, 72412539637, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208196 := by decide +kernel

def plan : Schedule 21700802798 21704133933 72400895687 72412539637 :=
  .leaf slice bounds.1

end Direct300.S6219
