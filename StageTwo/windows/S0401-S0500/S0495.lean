import Direct300.Schedule

namespace Direct300.S0495

def slice : Slice := ⟨1949326641, 1953064314, 5755935469, 5767567439, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233605 := by decide +kernel

def plan : Schedule 1949326641 1953064314 5755935469 5767567439 :=
  .leaf slice bounds.1

end Direct300.S0495
