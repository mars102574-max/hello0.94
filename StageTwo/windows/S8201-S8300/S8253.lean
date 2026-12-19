import Direct300.Schedule

namespace Direct300.S8253

def slice : Slice := ⟨28433078448, 28436369102, 96084688778, 96096332731, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205666 := by decide +kernel

def plan : Schedule 28433078448 28436369102 96084688778 96096332731 :=
  .leaf slice bounds.1

end Direct300.S8253
