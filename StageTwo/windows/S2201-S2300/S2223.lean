import Direct300.Schedule

namespace Direct300.S2223

def slice : Slice := ⟨8134627645, 8138114857, 25869396934, 25881041944, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217951 := by decide +kernel

def plan : Schedule 8134627645 8138114857 25869396934 25881041944 :=
  .leaf slice bounds.1

end Direct300.S2223
