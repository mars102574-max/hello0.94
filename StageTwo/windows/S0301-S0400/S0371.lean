import Direct300.Schedule

namespace Direct300.S0371

def slice : Slice := ⟨1482430622, 1486230533, 4312694039, 4324354306, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 237495 := by decide +kernel

def plan : Schedule 1482430622 1486230533 4312694039 4324354306 :=
  .leaf slice bounds.1

end Direct300.S0371
