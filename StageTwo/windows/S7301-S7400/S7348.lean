import Direct300.Schedule

namespace Direct300.S7348

def slice : Slice := ⟨25447719779, 25451026931, 85546914568, 85558558516, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206697 := by decide +kernel

def plan : Schedule 25447719779 25451026931 85546914568 85558558516 :=
  .leaf slice bounds.1

end Direct300.S7348
