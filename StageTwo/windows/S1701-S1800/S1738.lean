import Direct300.Schedule

namespace Direct300.S1738

def slice : Slice := ⟨6434180853, 6437707471, 20221567362, 20233212372, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220414 := by decide +kernel

def plan : Schedule 6434180853 6437707471 20221567362 20233212372 :=
  .leaf slice bounds.1

end Direct300.S1738
