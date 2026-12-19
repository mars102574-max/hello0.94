import Direct300.Schedule

namespace Direct300.S1917

def slice : Slice := ⟨7064014170, 7067524989, 22306024049, 22317669059, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219427 := by decide +kernel

def plan : Schedule 7064014170 7067524989 22306024049 22317669059 :=
  .leaf slice bounds.1

end Direct300.S1917
