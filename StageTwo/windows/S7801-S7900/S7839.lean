import Direct300.Schedule

namespace Direct300.S7839

def slice : Slice := ⟨27069249187, 27072547132, 91264093725, 91275737677, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206122 := by decide +kernel

def plan : Schedule 27069249187 27072547132 91264093725 91275737677 :=
  .leaf slice bounds.1

end Direct300.S7839
