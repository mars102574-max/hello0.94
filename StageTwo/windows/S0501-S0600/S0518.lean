import Direct300.Schedule

namespace Direct300.S0518

def slice : Slice := ⟨2035201975, 2038931434, 6023470769, 6035102740, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 233092 := by decide +kernel

def plan : Schedule 2035201975 2038931434 6023470769 6035102740 :=
  .leaf slice bounds.1

end Direct300.S0518
