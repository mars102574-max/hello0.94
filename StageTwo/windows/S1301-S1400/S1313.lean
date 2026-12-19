import Direct300.Schedule

namespace Direct300.S1313

def slice : Slice := ⟨4926072935, 4929645528, 15272438353, 15284083364, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223288 := by decide +kernel

def plan : Schedule 4926072935 4929645528 15272438353 15284083364 :=
  .leaf slice bounds.1

end Direct300.S1313
