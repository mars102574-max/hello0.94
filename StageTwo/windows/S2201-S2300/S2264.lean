import Direct300.Schedule

namespace Direct300.S2264

def slice : Slice := ⟨8277545310, 8281029630, 26346842321, 26358487329, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217770 := by decide +kernel

def plan : Schedule 8277545310 8281029630 26346842321 26358487329 :=
  .leaf slice bounds.1

end Direct300.S2264
