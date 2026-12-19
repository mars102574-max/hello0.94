import Direct300.Schedule

namespace Direct300.S2496

def slice : Slice := ⟨9084102438, 9087571402, 29048484508, 29060129518, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216811 := by decide +kernel

def plan : Schedule 9084102438 9087571402 29048484508 29060129518 :=
  .leaf slice bounds.1

end Direct300.S2496
