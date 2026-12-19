import Direct300.Schedule

namespace Direct300.S8360

def slice : Slice := ⟨28785081654, 28788370488, 97330591365, 97342235317, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205553 := by decide +kernel

def plan : Schedule 28785081654 28788370488 97330591365 97342235317 :=
  .leaf slice bounds.1

end Direct300.S8360
