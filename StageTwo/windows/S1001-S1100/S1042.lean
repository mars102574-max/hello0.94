import Direct300.Schedule

namespace Direct300.S1042

def slice : Slice := ⟨3953459646, 3957066964, 12118622850, 12130254821, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225458 := by decide +kernel

def plan : Schedule 3953459646 3957066964 12118622850 12130254821 :=
  .leaf slice bounds.1

end Direct300.S1042
