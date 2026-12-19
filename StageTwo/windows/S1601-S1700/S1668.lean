import Direct300.Schedule

namespace Direct300.S1668

def slice : Slice := ⟨6187082667, 6190615952, 19406416703, 19418061713, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220831 := by decide +kernel

def plan : Schedule 6187082667 6190615952 19406416703 19418061713 :=
  .leaf slice bounds.1

end Direct300.S1668
