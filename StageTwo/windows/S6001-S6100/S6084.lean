import Direct300.Schedule

namespace Direct300.S6084

def slice : Slice := ⟨21250884214, 21254218529, 70828962519, 70840606468, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208395 := by decide +kernel

def plan : Schedule 21250884214 21254218529 70828962519 70840606468 :=
  .leaf slice bounds.1

end Direct300.S6084
