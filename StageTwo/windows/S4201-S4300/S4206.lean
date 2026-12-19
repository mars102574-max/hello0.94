import Direct300.Schedule

namespace Direct300.S4206

def slice : Slice := ⟨14941286220, 14944675243, 48961450630, 48973095639, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211814 := by decide +kernel

def plan : Schedule 14941286220 14944675243 48961450630 48973095639 :=
  .leaf slice bounds.1

end Direct300.S4206
