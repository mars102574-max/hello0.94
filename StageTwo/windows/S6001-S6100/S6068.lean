import Direct300.Schedule

namespace Direct300.S6068

def slice : Slice := ⟨21197531928, 21200866625, 70642659327, 70654303276, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208419 := by decide +kernel

def plan : Schedule 21197531928 21200866625 70642659327 70654303276 :=
  .leaf slice bounds.1

end Direct300.S6068
