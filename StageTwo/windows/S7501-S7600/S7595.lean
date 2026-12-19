import Direct300.Schedule

namespace Direct300.S7595

def slice : Slice := ⟨26264003269, 26267305709, 88422970070, 88434614022, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206403 := by decide +kernel

def plan : Schedule 26264003269 26267305709 88422970070 88434614022 :=
  .leaf slice bounds.1

end Direct300.S7595
