import Direct300.Schedule

namespace Direct300.S7051

def slice : Slice := ⟨24464622930, 24467935982, 82088661594, 82100305542, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207066 := by decide +kernel

def plan : Schedule 24464622930 24467935982 82088661594 82100305542 :=
  .leaf slice bounds.1

end Direct300.S7051
