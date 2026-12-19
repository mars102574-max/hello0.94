import Direct300.Schedule

namespace Direct300.S5351

def slice : Slice := ⟨18800119082, 18803472120, 62293947606, 62305591554, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209565 := by decide +kernel

def plan : Schedule 18800119082 18803472120 62293947606 62305591554 :=
  .leaf slice bounds.1

end Direct300.S5351
