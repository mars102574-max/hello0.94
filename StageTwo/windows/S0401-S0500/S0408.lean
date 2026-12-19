import Direct300.Schedule

namespace Direct300.S0408

def slice : Slice := ⟨1622647714, 1626420741, 4743954111, 4755586083, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 235815 := by decide +kernel

def plan : Schedule 1622647714 1626420741 4743954111 4755586083 :=
  .leaf slice bounds.1

end Direct300.S0408
