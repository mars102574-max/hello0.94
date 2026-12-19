import Direct300.Schedule

namespace Direct300.S2239

def slice : Slice := ⟨8190414511, 8193900588, 26055717085, 26067362095, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217880 := by decide +kernel

def plan : Schedule 8190414511 8193900588 26055717085 26067362095 :=
  .leaf slice bounds.1

end Direct300.S2239
