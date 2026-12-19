import Direct300.Schedule

namespace Direct300.S0517

def slice : Slice := ⟨2031472168, 2035201975, 6011838800, 6023470769, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233113 := by decide +kernel

def plan : Schedule 2031472168 2035201975 6011838800 6023470769 :=
  .leaf slice bounds.1

end Direct300.S0517
