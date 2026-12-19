import Direct300.Schedule

namespace Direct300.S6043

def slice : Slice := ⟨21114156721, 21117492017, 70351560593, 70363204542, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208456 := by decide +kernel

def plan : Schedule 21114156721 21117492017 70351560593 70363204542 :=
  .leaf slice bounds.1

end Direct300.S6043
