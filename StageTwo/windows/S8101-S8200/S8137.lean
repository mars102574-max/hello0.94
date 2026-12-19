import Direct300.Schedule

namespace Direct300.S8137

def slice : Slice := ⟨28051245848, 28054538503, 94733990650, 94745634598, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205791 := by decide +kernel

def plan : Schedule 28051245848 28054538503 94733990650 94745634598 :=
  .leaf slice bounds.1

end Direct300.S8137
