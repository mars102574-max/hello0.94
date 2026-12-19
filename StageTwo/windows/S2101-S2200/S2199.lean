import Direct300.Schedule

namespace Direct300.S2199

def slice : Slice := ⟨8050913100, 8054402032, 25589916708, 25601561718, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218059 := by decide +kernel

def plan : Schedule 8050913100 8054402032 25589916708 25601561718 :=
  .leaf slice bounds.1

end Direct300.S2199
