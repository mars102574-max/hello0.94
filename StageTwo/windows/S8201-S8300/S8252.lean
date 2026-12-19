import Direct300.Schedule

namespace Direct300.S8252

def slice : Slice := ⟨28429787778, 28433078448, 96073044830, 96084688778, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205667 := by decide +kernel

def plan : Schedule 28429787778 28433078448 96073044830 96084688778 :=
  .leaf slice bounds.1

end Direct300.S8252
