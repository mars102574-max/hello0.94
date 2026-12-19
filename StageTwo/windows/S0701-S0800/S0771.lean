import Direct300.Schedule

namespace Direct300.S0771

def slice : Slice := ⟨2969232095, 2972891086, 8966359085, 8977991053, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228687 := by decide +kernel

def plan : Schedule 2969232095 2972891086 8966359085 8977991053 :=
  .leaf slice bounds.1

end Direct300.S0771
