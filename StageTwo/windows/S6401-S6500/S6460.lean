import Direct300.Schedule

namespace Direct300.S6460

def slice : Slice := ⟨22502942199, 22506267838, 75207087495, 75218731445, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207853 := by decide +kernel

def plan : Schedule 22502942199 22506267838 75207087495 75218731445 :=
  .leaf slice bounds.1

end Direct300.S6460
