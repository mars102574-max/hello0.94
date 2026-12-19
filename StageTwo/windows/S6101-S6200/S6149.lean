import Direct300.Schedule

namespace Direct300.S6149

def slice : Slice := ⟨21467565288, 21470898062, 71585819231, 71597463180, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208299 := by decide +kernel

def plan : Schedule 21467565288 21470898062 71585819231 71597463180 :=
  .leaf slice bounds.1

end Direct300.S6149
