import Direct300.Schedule

namespace Direct300.S1711

def slice : Slice := ⟨6338926762, 6342455916, 19907152108, 19918797118, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220573 := by decide +kernel

def plan : Schedule 6338926762 6342455916 19907152108 19918797118 :=
  .leaf slice bounds.1

end Direct300.S1711
