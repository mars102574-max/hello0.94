import Direct300.Schedule

namespace Direct300.S2822

def slice : Slice := ⟨10211805633, 10215255460, 32844757583, 32856402591, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215615 := by decide +kernel

def plan : Schedule 10211805633 10215255460 32844757583 32856402591 :=
  .leaf slice bounds.1

end Direct300.S2822
