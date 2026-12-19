import Direct300.Schedule

namespace Direct300.S8692

def slice : Slice := ⟨29876059221, 29879342564, 101196382569, 101208026519, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205209 := by decide +kernel

def plan : Schedule 29876059221 29879342564 101196382569 101208026519 :=
  .leaf slice bounds.1

end Direct300.S8692
