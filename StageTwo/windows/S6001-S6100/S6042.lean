import Direct300.Schedule

namespace Direct300.S6042

def slice : Slice := ⟨21110821401, 21114156721, 70339916644, 70351560593, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208458 := by decide +kernel

def plan : Schedule 21110821401 21114156721 70339916644 70351560593 :=
  .leaf slice bounds.1

end Direct300.S6042
