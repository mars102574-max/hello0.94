import Direct300.Schedule

namespace Direct300.S0980

def slice : Slice := ⟨3729481694, 3733099420, 11397440734, 11409072702, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226108 := by decide +kernel

def plan : Schedule 3729481694 3733099420 11397440734 11409072702 :=
  .leaf slice bounds.1

end Direct300.S0980
