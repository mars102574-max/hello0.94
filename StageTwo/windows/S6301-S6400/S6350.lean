import Direct300.Schedule

namespace Direct300.S6350

def slice : Slice := ⟨22136984686, 22140312805, 73926253062, 73937897011, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208008 := by decide +kernel

def plan : Schedule 22136984686 22140312805 73926253062 73937897011 :=
  .leaf slice bounds.1

end Direct300.S6350
