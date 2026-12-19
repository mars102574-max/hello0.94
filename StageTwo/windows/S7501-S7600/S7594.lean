import Direct300.Schedule

namespace Direct300.S7594

def slice : Slice := ⟨26260700811, 26264003269, 88411326122, 88422970070, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206404 := by decide +kernel

def plan : Schedule 26260700811 26264003269 88411326122 88422970070 :=
  .leaf slice bounds.1

end Direct300.S7594
