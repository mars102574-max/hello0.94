import Direct300.Schedule

namespace Direct300.S4205

def slice : Slice := ⟨14937897162, 14941286220, 48949805622, 48961450630, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211817 := by decide +kernel

def plan : Schedule 14937897162 14941286220 48949805622 48961450630 :=
  .leaf slice bounds.1

end Direct300.S4205
