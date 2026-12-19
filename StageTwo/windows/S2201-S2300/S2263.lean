import Direct300.Schedule

namespace Direct300.S2263

def slice : Slice := ⟨8274060920, 8277545310, 26335197313, 26346842321, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217775 := by decide +kernel

def plan : Schedule 8274060920 8277545310 26335197313 26346842321 :=
  .leaf slice bounds.1

end Direct300.S2263
