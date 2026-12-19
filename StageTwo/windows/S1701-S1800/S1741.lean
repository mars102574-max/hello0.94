import Direct300.Schedule

namespace Direct300.S1741

def slice : Slice := ⟨6444760427, 6448286766, 20256502390, 20268147400, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220397 := by decide +kernel

def plan : Schedule 6444760427 6448286766 20256502390 20268147400 :=
  .leaf slice bounds.1

end Direct300.S1741
