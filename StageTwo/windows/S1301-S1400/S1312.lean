import Direct300.Schedule

namespace Direct300.S1312

def slice : Slice := ⟨4922500216, 4926072935, 15260793346, 15272438353, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 223295 := by decide +kernel

def plan : Schedule 4922500216 4926072935 15260793346 15272438353 :=
  .leaf slice bounds.1

end Direct300.S1312
