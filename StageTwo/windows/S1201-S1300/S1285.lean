import Direct300.Schedule

namespace Direct300.S1285

def slice : Slice := ⟨4825988577, 4829564753, 14946378091, 14958023101, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223511 := by decide +kernel

def plan : Schedule 4825988577 4829564753 14946378091 14958023101 :=
  .leaf slice bounds.1

end Direct300.S1285
