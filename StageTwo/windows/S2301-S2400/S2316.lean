import Direct300.Schedule

namespace Direct300.S2316

def slice : Slice := ⟨8458638133, 8462118867, 26952382811, 26964027821, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217546 := by decide +kernel

def plan : Schedule 8458638133 8462118867 26952382811 26964027821 :=
  .leaf slice bounds.1

end Direct300.S2316
