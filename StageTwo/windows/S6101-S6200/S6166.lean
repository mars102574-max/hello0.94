import Direct300.Schedule

namespace Direct300.S6166

def slice : Slice := ⟨21524219247, 21527551622, 71783766368, 71795410320, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208274 := by decide +kernel

def plan : Schedule 21524219247 21527551622 71783766368 71795410320 :=
  .leaf slice bounds.1

end Direct300.S6166
