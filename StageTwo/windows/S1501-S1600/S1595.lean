import Direct300.Schedule

namespace Direct300.S1595

def slice : Slice := ⟨5928885446, 5932426017, 18556331013, 18567976024, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221286 := by decide +kernel

def plan : Schedule 5928885446 5932426017 18556331013 18567976024 :=
  .leaf slice bounds.1

end Direct300.S1595
