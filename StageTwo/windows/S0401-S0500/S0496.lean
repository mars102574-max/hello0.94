import Direct300.Schedule

namespace Direct300.S0496

def slice : Slice := ⟨1953064314, 1956801621, 5767567439, 5779199409, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233582 := by decide +kernel

def plan : Schedule 1953064314 1956801621 5767567439 5779199409 :=
  .leaf slice bounds.1

end Direct300.S0496
