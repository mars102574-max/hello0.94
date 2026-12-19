import Direct300.Schedule

namespace Direct300.S2200

def slice : Slice := ⟨8054402032, 8057890892, 25601561718, 25613206728, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218054 := by decide +kernel

def plan : Schedule 8054402032 8057890892 25601561718 25613206728 :=
  .leaf slice bounds.1

end Direct300.S2200
