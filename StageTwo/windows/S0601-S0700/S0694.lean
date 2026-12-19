import Direct300.Schedule

namespace Direct300.S0694

def slice : Slice := ⟨2686786099, 2690463480, 8070697424, 8082329392, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229837 := by decide +kernel

def plan : Schedule 2686786099 2690463480 8070697424 8082329392 :=
  .leaf slice bounds.1

end Direct300.S0694
