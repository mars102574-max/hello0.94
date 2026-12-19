import Direct300.Schedule

namespace Direct300.S6212

def slice : Slice := ⟨21677484204, 21680815502, 72319388042, 72331031992, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208207 := by decide +kernel

def plan : Schedule 21677484204 21680815502 72319388042 72331031992 :=
  .leaf slice bounds.1

end Direct300.S6212
