import Direct300.Schedule

namespace Direct300.S2758

def slice : Slice := ⟨9990901411, 9994354799, 32099476977, 32111121987, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215837 := by decide +kernel

def plan : Schedule 9990901411 9994354799 32099476977 32111121987 :=
  .leaf slice bounds.1

end Direct300.S2758
