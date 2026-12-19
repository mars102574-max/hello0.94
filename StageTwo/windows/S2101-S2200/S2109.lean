import Direct300.Schedule

namespace Direct300.S2109

def slice : Slice := ⟨7736609563, 7740105131, 24541865859, 24553510869, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218473 := by decide +kernel

def plan : Schedule 7736609563 7740105131 24541865859 24553510869 :=
  .leaf slice bounds.1

end Direct300.S2109
