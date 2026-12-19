import Direct300.Schedule

namespace Direct300.S4519

def slice : Slice := ⟨16000311572, 16003689573, 52606181698, 52617825648, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211126 := by decide +kernel

def plan : Schedule 16000311572 16003689573 52606181698 52617825648 :=
  .leaf slice bounds.1

end Direct300.S4519
