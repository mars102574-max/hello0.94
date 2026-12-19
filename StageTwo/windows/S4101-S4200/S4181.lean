import Direct300.Schedule

namespace Direct300.S4181

def slice : Slice := ⟨14856549052, 14859938968, 48670325396, 48681970406, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211870 := by decide +kernel

def plan : Schedule 14856549052 14859938968 48670325396 48681970406 :=
  .leaf slice bounds.1

end Direct300.S4181
