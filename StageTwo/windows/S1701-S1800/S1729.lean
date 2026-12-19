import Direct300.Schedule

namespace Direct300.S1729

def slice : Slice := ⟨6402437093, 6405964552, 20116762276, 20128407287, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220467 := by decide +kernel

def plan : Schedule 6402437093 6405964552 20116762276 20128407287 :=
  .leaf slice bounds.1

end Direct300.S1729
