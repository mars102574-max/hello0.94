import Direct300.Schedule

namespace Direct300.S6142

def slice : Slice := ⟨21444235208, 21447568147, 71504311585, 71515955533, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208309 := by decide +kernel

def plan : Schedule 21444235208 21447568147 71504311585 71515955533 :=
  .leaf slice bounds.1

end Direct300.S6142
