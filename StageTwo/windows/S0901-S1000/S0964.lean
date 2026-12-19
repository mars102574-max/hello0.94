import Direct300.Schedule

namespace Direct300.S0964

def slice : Slice := ⟨3671574317, 3675194846, 11211329221, 11222961190, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226284 := by decide +kernel

def plan : Schedule 3671574317 3675194846 11211329221 11222961190 :=
  .leaf slice bounds.1

end Direct300.S0964
